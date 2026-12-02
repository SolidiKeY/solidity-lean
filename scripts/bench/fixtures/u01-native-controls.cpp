// Standalone transport controls, not Lean/kernel acceptance tests.
#include "u01_kernel_observer.h"
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
using lean::u01_kernel_observer_begin;
using lean::u01_kernel_observer_end;
using lean::u01_kernel_observer_ensure_initialized;

static void require(bool b, char const * message) {
    if (!b) throw std::runtime_error(message);
}
static std::string start_ticks() {
    std::ifstream input("/proc/self/stat");
    std::string line; std::getline(input, line);
    auto end = line.rfind(')'); require(end != std::string::npos, "stat format");
    std::string tail = line.substr(end+2);
    for (unsigned field=3; field<22; ++field) {
        auto space=tail.find(' '); require(space != std::string::npos, "stat field");
        tail.erase(0, space+1);
    }
    return tail.substr(0, tail.find(' '));
}
static std::string sidecar_path() {
    auto directory=std::getenv("SOLKEY_U01_KERNEL_DIR"); require(directory, "missing directory");
    return std::string(directory)+"/"+std::to_string(::getpid())+":"+start_ticks()+".kernel-v1";
}
static std::vector<char> snapshot(std::string const & path) {
    std::ifstream input(path, std::ios::binary);
    require(input.good(), "sidecar unreadable");
    return std::vector<char>(std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>());
}
template<class F> static int observed(F fn, bool check=true, std::uint8_t kind=2) {
    auto token=u01_kernel_observer_begin(check, kind);
    try {
        int result=fn(); u01_kernel_observer_end(token, true); return result;
    } catch (...) {
        u01_kernel_observer_end(token, false); throw;
    }
}
int main(int argc, char ** argv) {
    try {
        bool unattended=argc==3 && std::string(argv[1])=="--unattended";
        require(argc==2 || unattended, "usage: controls MODE");
        std::string mode=argv[unattended ? 2 : 1];
        if (!unattended) {
            std::cout << "BOOT " << ::getpid() << '\n' << std::flush;
            std::string go; require(static_cast<bool>(std::getline(std::cin, go)), "missing start handshake");
        }
        u01_kernel_observer_ensure_initialized();
        if (mode=="off" || mode=="zero") {
            if (mode=="off") {
                require(u01_kernel_observer_begin(true,2)==0, "off allocated token");
                u01_kernel_observer_end(0, true);
            }
        } else if (mode=="resident") {
            std::cout << "READY\n" << std::flush;
            std::string go; require(static_cast<bool>(std::getline(std::cin,go)), "missing residency handshake");
        } else if (mode=="normal") {
            for (std::uint8_t k=0;k<7;++k) require(observed([]{ return 41; }, k%2==0,k)==41,"result changed");
        } else if (mode=="throw") {
            bool caught=false;
            try { observed([]()->int { throw std::runtime_error("original-error"); }); }
            catch (std::runtime_error const & e) { caught=std::string(e.what())=="original-error"; }
            require(caught,"original exception changed");
        } else if (mode=="nested") {
            require(observed([]{ return observed([]{return 17;},false,1); })==17,"nested result");
        } else if (mode=="concurrent") {
            std::atomic<unsigned> arrived{0}; std::atomic<bool> go{false};
            std::vector<std::thread> threads;
            for (unsigned j=0;j<8;++j) threads.emplace_back([&]{
                arrived.fetch_add(1);
                while (!go.load()) std::this_thread::yield();
                for (unsigned i=0;i<128;++i) observed([]{return observed([]{return 19;},false,1);});
            });
            while (arrived.load()!=8) std::this_thread::yield();
            go.store(true); for (auto & thread:threads) thread.join();
        } else if (mode=="capacity") {
            for (std::uint64_t i=0;i<lean::u01_kernel_wire::capacity;++i) {
                auto token=u01_kernel_observer_begin(true,2); require(token==i+1,"capacity token");
                u01_kernel_observer_end(token,true);
            }
            require(u01_kernel_observer_begin(true,2)==0,"overflow admitted");
        } else if (mode=="incomplete") {
            require(u01_kernel_observer_begin(true,2)==1,"missing incomplete token");
        } else if (mode=="duplicate") {
            auto token=u01_kernel_observer_begin(true,2);
            u01_kernel_observer_end(token,true); u01_kernel_observer_end(token,true);
        } else if (mode=="config") {
            require(::setenv("SOLKEY_U01_KERNEL_CONTEXT_SHA256",std::string(64,'c').c_str(),1)==0,"setenv");
            require(u01_kernel_observer_begin(true,2)==0,"configuration change accepted");
        } else if (mode=="fork" || mode=="fork_exec") {
            auto token=u01_kernel_observer_begin(true,2); require(token==1,"parent token");
            auto path=sidecar_path(); auto before=snapshot(path);
            pid_t child=::fork(); require(child>=0,"fork");
            if (child==0) {
                u01_kernel_observer_ensure_initialized();
                auto child_token=u01_kernel_observer_begin(true,2);
                u01_kernel_observer_end(token,true);
                if (child_token!=0) ::_exit(20);
                if (mode=="fork_exec") {
                    ::execl(argv[0],argv[0],"--unattended","zero",static_cast<char *>(nullptr));
                    ::_exit(21);
                }
                ::_exit(0);
            }
            int status=0; require(::waitpid(child,&status,0)==child,"waitpid");
            require(WIFEXITED(status) && WEXITSTATUS(status)==0,"child control failure");
            require(snapshot(path)==before,"child mutated parent mapping");
            u01_kernel_observer_end(token,true);
            std::cout << "CHILD " << child << '\n';
        } else throw std::runtime_error("unknown mode");
        std::cout << "PASS " << mode << '\n';
        return 0;
    } catch (std::exception const & e) {
        std::cerr << "CONTROL_FAILURE: " << e.what() << '\n'; return 3;
    }
}
