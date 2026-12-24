#!/bin/bash
set -eu
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lake build MathProofs.CascadeAggregate MathProofs.JetBridge MathProofs.JetExample MathProofs.JetSimultaneous
lake env lean Audit.lean > audit.log
cat audit.log
python3 - <<'PY'
from pathlib import Path
import re
s=' '.join(Path('audit.log').read_text().split())
names=re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(),re.M)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for n in names:
 match = re.search(re.escape("'" + n + "' depends on axioms: [") + r"([^\]]*)\]", s)
 if not match or not set(match.group(1).split(', ')) <= allowed:
  raise SystemExit('Check axiom report for '+n)
print('Passed',len(names),'axiom checks.')
PY
