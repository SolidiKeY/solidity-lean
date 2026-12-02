#include "u01_kernel_observer.h"
#if defined(SOLKEY_U01_KERNEL_OBSERVER) && SOLKEY_U01_KERNEL_OBSERVER
#if !defined(__linux__) || !defined(__SIZEOF_POINTER__) || __SIZEOF_POINTER__ != 8
#error "U01 observer requires native64-bit Linux"
#endif
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "U01 observer v1 requires little endian"
#endif
#if !defined(__x86_64__) && !defined(__aarch64__)
#error "U01 observer v1 supports only x86_64/aarch64"
#endif
#ifndef SOLKEY_U01_SDK_ID
#error "U01 observer requires source/patch/build descriptor SHA256"
#endif
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <climits>
#include <fcntl.h>
#include <sched.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

namespace lean {
namespace {
using namespace u01_kernel_wire;
using u64 = std::uint64_t;
static_assert(sizeof(u64) == 8, "v1 requires64-bit words");
static_assert(__atomic_always_lock_free(8, nullptr), "v1 requires lock-free64-bit atomics");
// Zero/constant initialization only: callable before Lean's runtime initialization.
u64 owner_pid = 0, init_state = 0; // 0=new,1=initializing,2=off,3=ready,4=failed
unsigned char * mapping = nullptr;
char configured_directory[4096] = {};
char configured_context[65] = {};
constexpr char upstream[] = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b";
constexpr char sdk[] = SOLKEY_U01_SDK_ID;
constexpr char failure_message[] = "U01_TELEMETRY_ERROR: native kernel observer invalid\n";
constexpr char fork_message[] = "U01_TELEMETRY_ERROR: fork-child kernel observation unsupported\n";

void diagnostic(bool forked = false) noexcept {
    // Never block a kernel operation or raise SIGPIPE for telemetry diagnostics.
    // Socket stderr permits a best-effort message; other stderr kinds safely
    // return ENOTSOCK. Missing READY/poison/worker-roster checks remain decisive.
    if (forked) {
        auto ignored = ::send(STDERR_FILENO, fork_message, sizeof(fork_message)-1,
                              MSG_DONTWAIT | MSG_NOSIGNAL); (void)ignored;
    } else {
        auto ignored = ::send(STDERR_FILENO, failure_message, sizeof(failure_message)-1,
                              MSG_DONTWAIT | MSG_NOSIGNAL); (void)ignored;
    }
}

bool owns_process() noexcept {
    u64 current = static_cast<u64>(::getpid());
    u64 owner = __atomic_load_n(&owner_pid, __ATOMIC_ACQUIRE);
    if (owner == 0) {
        u64 expected = 0;
        __atomic_compare_exchange_n(&owner_pid, &expected, current, false,
                                    __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
        owner = __atomic_load_n(&owner_pid, __ATOMIC_ACQUIRE);
    }
    if (owner == current) return true;
    diagnostic(true);
    return false; // Must precede access to inherited state, locks or mappings.
}

u64 * word(std::size_t offset) noexcept { return reinterpret_cast<u64 *>(mapping + offset); }
u64 load(std::size_t offset) noexcept { return __atomic_load_n(word(offset), __ATOMIC_ACQUIRE); }
void store(std::size_t offset, u64 value) noexcept { __atomic_store_n(word(offset), value, __ATOMIC_RELEASE); }
void poison_with(u64 reason) noexcept {
    if (!owns_process()) return;
    if (mapping) __atomic_fetch_or(word(poison), reason, __ATOMIC_RELAXED);
    diagnostic();
}

bool hex_digest(char const * value) noexcept {
    if (!value || ::strnlen(value, 65) != 64) return false;
    for (unsigned i = 0; i < 64; ++i)
        if (!((value[i] >= '0' && value[i] <= '9') || (value[i] >= 'a' && value[i] <= 'f'))) return false;
    return true;
}

bool now_ns(u64 & result) noexcept {
    struct timespec ts;
    if (::clock_gettime(CLOCK_MONOTONIC, &ts) != 0 || ts.tv_sec < 0 ||
        ts.tv_nsec < 0 || ts.tv_nsec >= 1000000000) return false;
    u64 seconds = static_cast<u64>(ts.tv_sec), nanos = static_cast<u64>(ts.tv_nsec);
    if (seconds > (UINT64_MAX - nanos) / 1000000000ULL) return false;
    result = seconds * 1000000000ULL + nanos;
    return true;
}

bool process_start(u64 & result) noexcept {
    int fd = ::open("/proc/self/stat", O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    char stat[4096];
    ssize_t n;
    do { n = ::read(fd, stat, sizeof(stat)-1); } while (n < 0 && errno == EINTR);
    int closed = ::close(fd);
    if (closed != 0 || n <= 0 || static_cast<std::size_t>(n) >= sizeof(stat)-1) return false;
    stat[n] = 0;
    char * cursor = ::strrchr(stat, ')');
    if (!cursor) return false;
    ++cursor;
    // Field3 follows the final ')' of comm. starttime is field22.
    for (unsigned field = 3; field <= 22; ++field) {
        while (*cursor == ' ') ++cursor;
        if (!*cursor) return false;
        char * end = cursor;
        while (*end && *end != ' ' && *end != '\n') ++end;
        if (field == 22) {
            if (cursor == end) return false;
            u64 value = 0;
            for (; cursor != end; ++cursor) {
                if (*cursor < '0' || *cursor > '9') return false;
                unsigned digit = static_cast<unsigned>(*cursor-'0');
                if (value > (UINT64_MAX-digit)/10) return false;
                value = value*10+digit;
            }
            result = value;
            return true;
        }
        cursor = end;
    }
    return false;
}

bool configuration_matches() noexcept {
    char const * directory = ::getenv("SOLKEY_U01_KERNEL_DIR");
    char const * context = ::getenv("SOLKEY_U01_KERNEL_CONTEXT_SHA256");
    char const * telemetry = ::getenv("SOLKEY_U01_TELEMETRY");
    if (!directory || !context || !telemetry || !*telemetry ||
        ::strnlen(directory, sizeof(configured_directory)) >= sizeof(configured_directory) ||
        !hex_digest(context)) return false;
    return ::strcmp(directory, configured_directory) == 0 &&
           ::strcmp(context, configured_context) == 0;
}

bool initialize_mapping() noexcept {
    char const * directory = ::getenv("SOLKEY_U01_KERNEL_DIR");
    char const * context = ::getenv("SOLKEY_U01_KERNEL_CONTEXT_SHA256");
    char const * telemetry = ::getenv("SOLKEY_U01_TELEMETRY");
    if (!directory || directory[0] != '/' || !hex_digest(context) || !hex_digest(sdk) ||
        !telemetry || !*telemetry) return false;
    std::size_t length = ::strnlen(directory, sizeof(configured_directory));
    if (length >= sizeof(configured_directory)) return false;
    ::memcpy(configured_directory, directory, length+1);
    ::memcpy(configured_context, context, 65);
    u64 start;
    if (!process_start(start)) return false;
    int dirfd = ::open(directory, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (dirfd < 0) return false;
    struct stat ds;
    if (::fstat(dirfd, &ds) != 0 || ds.st_uid != ::geteuid() || (ds.st_mode & 0077) != 0) {
        ::close(dirfd); return false;
    }
    char filename[96];
    int size = ::snprintf(filename, sizeof(filename), "%llu:%llu.kernel-v1",
                         static_cast<unsigned long long>(::getpid()),
                         static_cast<unsigned long long>(start));
    if (size <= 0 || static_cast<std::size_t>(size) >= sizeof(filename)) { ::close(dirfd); return false; }
    int fd = ::openat(dirfd, filename, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0600);
    int dc = ::close(dirfd);
    if (fd < 0) return false;
    // Preserve failed files as rejection evidence; never unlink/reuse collisions.
    if (dc != 0 || ::posix_fallocate(fd, 0, static_cast<off_t>(file_bytes)) != 0) {
        ::close(fd); return false;
    }
    struct stat fs;
    if (::fstat(fd, &fs) != 0 || !S_ISREG(fs.st_mode) || fs.st_size != static_cast<off_t>(file_bytes)) {
        ::close(fd); return false;
    }
    void * address = ::mmap(nullptr, file_bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    int fc = ::close(fd);
    if (address == MAP_FAILED) return false;
    mapping = static_cast<unsigned char *>(address);
    if (fc != 0) return false;
    // Fault every mapping page before READY, so the fixed reservation enters
    // measured resident memory rather than existing only as virtual capacity.
    // No mlock/new memory allowance: the normal OS may reclaim pages later.
    ::memset(mapping, 0, static_cast<std::size_t>(file_bytes));
    ::memcpy(mapping + magic, "U01KERN1", 8);
    store(version, 1); store(header_size, header_bytes); store(record_size, record_bytes);
    store(slot_capacity, capacity); store(total_size, file_bytes);
    store(endian_tag, 0x0102030405060708ULL);
#if defined(__x86_64__)
    store(architecture, 1);
#else
    store(architecture, 2);
#endif
    store(pid, static_cast<u64>(::getpid())); store(start_ticks, start); store(clock_id, 1);
    ::memcpy(mapping + sdk_sha256, sdk, 64);
    ::memcpy(mapping + upstream_commit, upstream, 40);
    ::memcpy(mapping + context_sha256, context, 64);
    u64 time;
    if (!now_ns(time)) { poison_with(clock_error); return false; }
    store(ready_mono_ns, time);
    store(ready, 1);
    return true;
}

bool increment(std::size_t offset, u64 & value, u64 ceiling = UINT64_MAX) noexcept {
    value = load(offset);
    while (value < ceiling) {
        if (__atomic_compare_exchange_n(word(offset), &value, value+1, false,
                                        __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) { ++value; return true; }
    }
    return false;
}
void drop() noexcept {
    u64 value;
    if (!increment(dropped, value)) poison_with(counter_overflow);
}
bool enabled() noexcept {
    if (!owns_process()) return false;
    u01_kernel_observer_ensure_initialized();
    if (__atomic_load_n(&init_state, __ATOMIC_ACQUIRE) != 3) return false;
    if (!configuration_matches()) { poison_with(config_error); return false; }
    return true;
}
}

void u01_kernel_observer_ensure_initialized() noexcept {
    if (!owns_process()) return;
    u64 state = __atomic_load_n(&init_state, __ATOMIC_ACQUIRE);
    if (state >= 2) {
        if (state == 2 && (::getenv("SOLKEY_U01_KERNEL_DIR") || ::getenv("SOLKEY_U01_KERNEL_CONTEXT_SHA256"))) {
            __atomic_store_n(&init_state, 4, __ATOMIC_RELEASE); diagnostic();
        }
        return;
    }
    u64 expected = 0;
    if (__atomic_compare_exchange_n(&init_state, &expected, 1, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
        if (!::getenv("SOLKEY_U01_KERNEL_DIR") && !::getenv("SOLKEY_U01_KERNEL_CONTEXT_SHA256")) {
            __atomic_store_n(&init_state, 2, __ATOMIC_RELEASE); return;
        }
        bool ok = initialize_mapping();
        if (!ok) poison_with(setup_error);
        __atomic_store_n(&init_state, ok ? 3 : 4, __ATOMIC_RELEASE);
    } else {
        while (__atomic_load_n(&init_state, __ATOMIC_ACQUIRE) == 1) ::sched_yield();
    }
}

std::uint64_t u01_kernel_observer_begin(bool check, std::uint8_t kind) noexcept {
    if (!enabled()) return 0;
    if (kind > 6) { poison_with(token_error); return 0; }
    u64 id;
    if (!increment(started, id, capacity)) { drop(); poison_with(capacity_error); return 0; }
    u64 ignored;
    if (!increment(active, ignored)) { poison_with(counter_overflow); return 0; }
    std::size_t base = header_bytes + (id-1)*record_bytes;
    store(base + token, id);
    long tid = ::syscall(SYS_gettid);
    if (tid <= 0) { poison_with(thread_error); return 0; }
    store(base + thread_id, static_cast<u64>(tid));
    store(base + flags, (check ? requested_check : 0) | (static_cast<u64>(kind) << kind_shift));
    u64 time;
    if (!now_ns(time)) { poison_with(clock_error); return 0; }
    store(base + start_ns, time);
    return id;
}

void u01_kernel_observer_end(std::uint64_t id, bool normal) noexcept {
    // Even token0 must check PID before touching inherited state.
    if (!owns_process()) return;
    if (!id) return;
    u64 time;
    bool timestamp_ok = now_ns(time);
    if (!enabled()) return;
    if (id > capacity || id > load(started)) { poison_with(token_error); return; }
    std::size_t base = header_bytes + (id-1)*record_bytes;
    if (load(base + token) != id) { poison_with(token_error); return; }
    u64 expected = 0;
    // Reserve completion so a duplicate end cannot race writes to a valid slot.
    if (!__atomic_compare_exchange_n(word(base + commit), &expected, UINT64_MAX, false,
                                    __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) { poison_with(token_error); return; }
    if (!timestamp_ok || time < load(base + start_ns)) { poison_with(clock_error); return; }
    store(base + end_ns, time);
    if (normal) __atomic_fetch_or(word(base + flags), returned_normally, __ATOMIC_RELAXED);
    store(base + commit, id);
    u64 count;
    if (!increment(completed, count)) { poison_with(counter_overflow); return; }
    count = load(active);
    while (count != 0) {
        if (__atomic_compare_exchange_n(word(active), &count, count-1, false,
                                        __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return;
    }
    poison_with(counter_overflow);
}
}
#endif
