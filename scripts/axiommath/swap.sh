#!/usr/bin/env bash
# Memory for a build on AxiomMath: memory and swap of 30 GB together, and vm.max_map_count at
# least 262144; without them it fails with "failed to read file ...olean".  Idempotent; called by
# scripts/setup.sh and scripts/axiommath/resume_build.sh.
#
# When memory and swap are less, it turns on a swap file of 16 GB, made when it is missing:
# /home/user/.swapfile where /home/user can be written, else ~/.swapfile.  This needs root.  Where
# it is not possible, a warning says what is missing and the exit status is 0: the modules on
# Mathlib alone are built without it.
set -u
size=16G
swap=/home/user/.swapfile
[ -w "$(dirname "$swap")" ] || swap="$HOME/.swapfile"
warn() { echo "warning: $*; the builds on AxiomMath may fail, those on Mathlib alone are not concerned" >&2; }
total() { free -m | awk '/^(Mem|Swap):/{s += $2} END{print s + 0}'; }

if [ "$(total)" -lt 30000 ]; then
  made=
  if swapon --show=NAME --noheadings 2>/dev/null | grep -qxF "$swap"; then
    warn "memory and swap are $(total) MB with $swap turned on, less than 30 GB"
  elif [ "$(id -u)" -ne 0 ]; then
    warn "memory and swap are $(total) MB, less than 30 GB, and only root turns swap on (sudo $0)"
  elif [ ! -f "$swap" ] && ! { made=1; fallocate -l "$size" "$swap" && chmod 600 "$swap" \
      && mkswap -q "$swap"; }; then
    rm -f "$swap"; warn "no swap file of $size could be made at $swap"
  elif ! swapon "$swap"; then
    [ -z "$made" ] || rm -f "$swap"; warn "swap could not be turned on"
  fi
fi
maps() { [ "$(sysctl -n vm.max_map_count)" -ge 262144 ]; }
maps || sysctl -qw vm.max_map_count=262144 2>/dev/null; maps \
  || warn "vm.max_map_count is below 262144 (sudo sysctl -w vm.max_map_count=262144)"
# A compile of the full library maps about 15 GB of `.olean` files; with the default read-ahead
# their pages push each other out of a 16 GB memory, and a build is about ten times as slow.  A
# restart of the container sets the default again.
read_ahead="/sys/block/$(basename "$(df --output=source "$(dirname "$0")" | tail -1)")/queue/read_ahead_kb"
[ ! -w "$read_ahead" ] || echo 16 > "$read_ahead"
exit 0
