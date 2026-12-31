#!/usr/bin/env bash
# sampled.sh PEAK CMD...: CMD in a cgroup of its own (a scope of the user's systemd), whose memory's peaks go to PEAK, sampled every 10 ms
# (bench/cgroup-anon-peak.py). Exits with CMD's status. The measured builds of leap (validate-builds.sh) and of stock (stock-wall.py) run in it
# alike, inside the window that is timed.
set -euo pipefail
here=$(dirname "$(readlink -f "$0")") peak=$1
shift
slice=$(python3 -B "$here/caller_slice.py")
PEAK=$peak SAMPLER=$here/cgroup-anon-peak.py XDG_RUNTIME_DIR=/run/user/$(id -u) \
  exec /usr/bin/systemd-run --user --scope --slice="$slice" -q --collect -p MemoryAccounting=yes bash -c \
    'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
     "$@"; status=$?; kill $sampler; wait $sampler; exit $status' _ "$@"
