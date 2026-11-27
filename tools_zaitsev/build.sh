#!/bin/bash
# Compile the given Zaitsev modules (default: all, in dependency order) one at a time via lc.sh,
# writing .olean/.ilean files; stops at the first module with an error.
cd "$(dirname "$0")/.." || exit 1
LC="/Users/shrey/claude lean compilation/lc.sh"
mods="$*"; [ -z "$mods" ] && mods=$(python3 tools_zaitsev/order.py)
for m in $mods; do
  f=$(echo "$m" | tr . /).lean; o=.lake/build/lib/lean/$(echo "$m" | tr . /)
  mkdir -p "$(dirname "$o")"
  echo "== $m"
  "$LC" "$f" -o "$o.olean" -i "$o.ilean" > "tools_zaitsev/log_$m.txt" 2>&1
  rc=$?
  grep -E "error" "tools_zaitsev/log_$m.txt" | head -30
  if [ $rc -ne 0 ]; then echo "FAILED $m"; exit 1; fi
done
echo ALL_OK
