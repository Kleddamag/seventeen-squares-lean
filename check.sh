#!/bin/sh
# Checks the whole proof from scratch, with as many processes as memory and processor allow:  ./check.sh
# With fewer, for example two:  LEAN_NUM_THREADS=2 ./check.sh
# Needs Lean's installer elan (https://lean-lang.org/install) and, for the first run, the internet for the compiled Mathlib.
set -e
cd "$(dirname "$0")"
bytes=$(sysctl -n hw.memsize 2>/dev/null || echo $(($(getconf _PHYS_PAGES) * $(getconf PAGE_SIZE))))
n=$((bytes / 2147483648)); cores=$(getconf _NPROCESSORS_ONLN); n=$((n < cores ? n : cores))  # one process for every 2 GB, at most one per core
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$((n > 1 ? n : 1))}"
# is every file the one that files.txt lists? A certificate that was cut off would otherwise only fail late
sum="shasum -a 256"; command -v shasum > /dev/null || sum=sha256sum
awk '{print $5 "  " $6}' files.txt | $sum -c --quiet -
lake exe cache get
rm -rf .lake/build
lake build
# Lean's second program reads the compiled files again and checks every theorem in them, one file at a time
find Seventeen -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | lake env xargs -n 1 -P "$LEAN_NUM_THREADS" leanchecker
echo "accepted"
