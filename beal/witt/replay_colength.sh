#!/bin/bash
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lake build ActiveTarget
lake env lean ColengthAudit.lean > colength-axioms.log
cat colength-axioms.log
python3 - <<'PY'
from pathlib import Path
import re
s = ' '.join(Path('colength-axioms.log').read_text().split())
names = re.findall(r'^#print axioms (\S+)', Path('ColengthAudit.lean').read_text(), re.M)
if len(names) != 20: raise SystemExit('Missing audit target')
for n in names:
    m = re.search(re.escape("'" + n + "' depends on axioms: [") + r"([^\]]*)\]", s)
    if not m or not set(m.group(1).split(', ')) <= {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit('Inspect ' + n)
print('PASS: 20 axiom checks.')
PY
python3 finite_check.py
