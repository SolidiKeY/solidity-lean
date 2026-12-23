import resource, subprocess, sys, time
# usage: ptime.py OUTFILE cmd...   writes "wall_s maxrss_kb" to OUTFILE, exits with cmd's code
out, cmd = sys.argv[1], sys.argv[2:]
t = time.monotonic(); rc = subprocess.call(cmd); w = time.monotonic() - t
open(out, "w").write(f"{w:.1f} {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}\n")
sys.exit(rc)
