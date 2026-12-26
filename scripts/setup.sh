#!/usr/bin/env bash
# Make a container ready to build, or report whether it is.  Idempotent; run at the repository
# root of a fresh container, and again after every container restart.
#
#   scripts/setup.sh           the toolchain of `lean-toolchain`, swap, vm.max_map_count,
#                              bubblewrap, Mathlib's cache
#   scripts/setup.sh status    one line each: toolchain, memory, disk, the recorded build
#
# The toolchain is unpacked by hand because the session proxy refuses `elan toolchain install`.
# Swap, `vm.max_map_count` and the read-ahead are set by scripts/axiommath/swap.sh, which goes on
# with a warning where it may not set them.  bubblewrap, which only Lake's comparator needs, is
# installed by root where `apt-get` exists; else, or if that fails, a warning gives the command.
# `lake` is found by a new terminal; in the present one, set the path that the last line prints.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
V=$(sed 's/.*:v//' lean-toolchain)
TC="$HOME/.elan/toolchains/leanprover--lean4---v$V"

if [ "${1:-}" = status ]; then
  echo "toolchain: $( [ -x "$TC/bin/lean" ] && echo "v$V installed" || echo "v$V MISSING")"
  echo "memory:    $(free -g | awk '/^Mem/{print $2}') GB, swap $(free -g | awk '/^Swap/{print $2}') GB," \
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
scripts/axiommath/swap.sh
if ! command -v bwrap > /dev/null; then
  if [ "$(id -u)" -eq 0 ] && command -v apt-get > /dev/null; then
    { apt-get update && apt-get install -y bubblewrap; } > /dev/null 2>&1 || true
  fi
  command -v bwrap > /dev/null || echo "warning: bubblewrap is missing; only Lake's comparator needs it:" \
    "sudo apt-get update && sudo apt-get install -y bubblewrap" >&2
fi
lean --version
lake exe cache get
"$0" status
echo 'in this terminal:  export PATH="$HOME/.elan/bin:$PATH"'
