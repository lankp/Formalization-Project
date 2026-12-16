#!/usr/bin/env bash
# Keep a long build alive across container restarts.
#
#   scripts/axiommath/resume_build.sh start <Target>...   record the targets and start the build
#   scripts/axiommath/resume_build.sh                     restart the recorded build if it died
#   scripts/axiommath/resume_build.sh status              one line: running, finished, failed, none
#   scripts/axiommath/resume_build.sh wait [seconds]      wait for the build, at most 540 s (the
#                                                         default), restarting it if it was cut
#                                                         off; then the status line and the free
#                                                         disk; exit 1 if the build failed
#   scripts/axiommath/resume_build.sh stop                forget the targets, stop the governor
#
# The targets are recorded in `.scratch/build-target` (untracked) and the log is
# `.scratch/build.log`, which `build.sh` ends with `exit=<status>`.  Without arguments the script
# does nothing when no target is recorded, when a `lake build` runs, or when the log ends with an
# `exit=` line (finished, or failed with an error to read: a failed build is not restarted).
# Otherwise the build was cut off (the container was reclaimed or restarted): it restores swap
# and `vm.max_map_count`, starts the memory governor if none runs, and starts `build.sh`
# detached; Lake skips what is built.  The session-start hook of `.claude/settings.json` calls
# it.  A session that waits for a build calls `wait` again and again, one call per turn: the
# call keeps the session active, so that its container is not reclaimed, and restarts the build
# after a container restart under the running session, which the hook does not see.
set -u
cd "$(dirname "$0")/../.."
marker=.scratch/build-target; log=.scratch/build.log
mkdir -p .scratch
running() { pgrep -f 'bin/lake build' > /dev/null || pgrep -f 'scripts/axiommath/build\.sh' > /dev/null; }
last() { [ -f "$log" ] && tail -n 1 "$log" || true; }
case "${1:-resume}" in
  start) shift; [ $# -gt 0 ] || { echo "usage: $0 start <Target>..." >&2; exit 2; }
    echo "$*" > "$marker"; rm -f "$log" ;;
  stop) rm -f "$marker"; pkill -f scripts/axiommath/governor.sh; exit 0 ;;
  status)
    if [ ! -f "$marker" ]; then echo "none"
    elif running; then echo "running: $(cat "$marker"); $(grep -c '^✔' "$log" 2>/dev/null) modules built in this run"
    else case "$(last)" in
      "exit=0 "*) echo "finished: $(cat "$marker") ($(last))" ;;
      exit=*) echo "failed: $(cat "$marker") ($(last)); read $log" ;;
      *) echo "cut off: $(cat "$marker"); run $0 to restart" ;;
    esac; fi
    exit 0 ;;
  wait) limit="${2:-540}"
    case "$limit" in ''|*[!0-9]*) echo "usage: $0 wait [seconds]" >&2; exit 2 ;; esac
    end=$((SECONDS + limit))
    while [ -f "$marker" ]; do
      case "$(last)" in exit=*) running || break ;; esac
      running || "$0" resume
      [ "$SECONDS" -lt "$end" ] || break
      sleep 10
    done
    echo "$("$0" status); $(df -h --output=avail . | tail -1 | tr -d ' ') free"
    case "$(last)" in "exit=0 "*) exit 0 ;; exit=*) running || exit 1 ;; esac
    exit 0 ;;
  resume) ;;
  *) echo "unknown argument $1" >&2; exit 2 ;;
esac
[ -f "$marker" ] || exit 0
running && exit 0
case "$(last)" in exit=*) exit 0 ;; esac
if [ -f /home/user/.swapfile ] && ! swapon --show=NAME --noheadings | grep -q /home/user/.swapfile; then
  swapon /home/user/.swapfile
fi
[ "$(sysctl -n vm.max_map_count)" -ge 262144 ] || sysctl -qw vm.max_map_count=262144
pgrep -f scripts/axiommath/governor.sh > /dev/null \
  || nohup setsid scripts/axiommath/governor.sh > /dev/null 2>&1 < /dev/null &
# shellcheck disable=SC2046
nohup setsid scripts/axiommath/build.sh . "$log" $(cat "$marker") > /dev/null 2>&1 < /dev/null &
echo "build restarted: $(cat "$marker")"
