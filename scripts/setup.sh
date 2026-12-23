#!/usr/bin/env bash
# Make a container ready to build, or report whether it is.  Idempotent; run at the repository
# root of a fresh container, and again after every container restart.
#
#   scripts/setup.sh           the toolchain of `lean-toolchain`, swap, vm.max_map_count,
#                              Mathlib's cache
#   scripts/setup.sh status    one line each: toolchain, memory, disk, the recorded build
#
# The toolchain is unpacked by hand because the session proxy refuses `elan toolchain install`.
# Swap is a 16 GB file at /home/user/.swapfile, created when it is missing; a build of AxiomMath
# without it, or with the default `vm.max_map_count`, fails with "failed to read file ...olean".
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
V=$(sed 's/.*:v//' lean-toolchain)
TC="$HOME/.elan/toolchains/leanprover--lean4---v$V"
SWAP=/home/user/.swapfile
swap_on() { swapon --show=NAME --noheadings 2>/dev/null | grep -q "$SWAP"; }

if [ "${1:-}" = status ]; then
  echo "toolchain: $( [ -x "$TC/bin/lean" ] && echo "v$V installed" || echo "v$V MISSING")"
  echo "memory:    $(free -g | awk '/^Mem/{print $2}') GB, swap $(swap_on && echo on || echo OFF)," \
       "vm.max_map_count $(sysctl -n vm.max_map_count), up $(uptime -p | sed 's/^up //')"
  echo "disk:      $(df -h --output=avail . | tail -1 | tr -d ' ') free"
  echo "build:     $(scripts/axiommath/resume_build.sh status)"
  exit 0
fi
[ $# -eq 0 ] || { echo "usage: $0 [status]" >&2; exit 2; }

set -e
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
fi
if [ ! -x "$TC/bin/lean" ]; then
  python3 -c 'import zstandard' 2>/dev/null || pip install -q zstandard
  mkdir -p "$HOME/.elan/toolchains"
  A="lean-$V-linux.tar.zst"; T=$(mktemp)
  curl -sSfL "https://releases.lean-lang.org/lean4/v$V/$A" -o "$T" \
    || curl -sSfL "https://github.com/leanprover/lean4/releases/download/v$V/$A" -o "$T"
  python3 -c 'import sys, zstandard; zstandard.ZstdDecompressor().copy_stream(sys.stdin.buffer, sys.stdout.buffer)' \
    < "$T" | tar -x -C "$HOME/.elan/toolchains"
  rm -f "$T"
  mv "$HOME/.elan/toolchains/lean-$V-linux" "$TC"
fi
if ! swap_on; then
  if [ ! -f "$SWAP" ]; then
    fallocate -l 16G "$SWAP"; chmod 600 "$SWAP"; mkswap -q "$SWAP"
  fi
  swapon "$SWAP"
fi
[ "$(sysctl -n vm.max_map_count)" -ge 262144 ] || sysctl -qw vm.max_map_count=262144
# A compile of the full library maps about 15 GB of `.olean` files; with the default read-ahead
# their pages push each other out of a 16 GB memory.
READ_AHEAD="/sys/block/$(basename "$(df --output=source . | tail -1)")/queue/read_ahead_kb"
[ ! -w "$READ_AHEAD" ] || echo 16 > "$READ_AHEAD"
lean --version
lake exe cache get
exec "$0" status
