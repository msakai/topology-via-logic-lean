#!/bin/sh
# Checks to run before every commit. Usage: scripts/check.sh
set -eu
cd "$(dirname "$0")/.."

# Every module of the library is imported by the root file.
find TopologyViaLogic -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | sort > .lake/modules.txt
sed -n 's/^public import //p' TopologyViaLogic.lean | sort | diff .lake/modules.txt - ||
  { echo "TopologyViaLogic.lean does not import exactly the modules of the library"; exit 1; }

# Style: no `sorry`, no new axioms, lines of at most 100 characters.
if grep -rnE 'sorry|axiom|native_decide' TopologyViaLogic; then
  echo "forbidden word found (also avoid these words in comments)"; exit 1
fi
if LC_ALL="${CHECK_LOCALE:-en_US.UTF-8}" grep -rnE '^.{101,}$' TopologyViaLogic scripts --include='*.lean'
then
  echo "line longer than 100 characters"; exit 1
fi

# The build must succeed without warnings.
lake build --wfail
lake env lean scripts/Audit.lean
