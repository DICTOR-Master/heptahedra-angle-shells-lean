# Check that Solution.lean repeats Challenge.lean word for word: the definitions block (from `namespace HeptaShells` to
# `-- END DEFINITIONS`) and every theorem statement. The comparator (scripts/verify-comparator.sh) is the final judge.
# Usage: python3 scripts/compare_statements.py Challenge.lean Solution.lean
import re, sys
C, S = open(sys.argv[1]).read(), open(sys.argv[2]).read()
norm = lambda t: ' '.join(t.split())
def block(t):
    return t[t.index('namespace HeptaShells'):t.index('-- END DEFINITIONS')]
def theorems(t):
    t = t[t.index('-- END DEFINITIONS'):]
    if '\nend Bridge\n' in t:
        t = t[t.index('\nend Bridge\n'):]   # the lemmas of the section Bridge are not statements of the entry
    return {m.group(1): norm(m.group(0)) for m in re.finditer(r'^theorem (\S+)(.*?):= by$', t, re.S | re.M)}
bad = 0
if block(C) != block(S):
    bad += 1; print('DEFINITIONS BLOCK DIFFERS')
tc, ts = theorems(C), theorems(S)
for n, t in tc.items():
    if ts.get(n) != t:
        bad += 1; print('THEOREM DIFFERS OR MISSING:', n)
for n in ts:
    if n not in tc:
        bad += 1; print('THEOREM AFTER THE BRIDGE ONLY IN Solution.lean:', n)
if re.search(r'\bsorry\b', re.sub(r'/-.*?-/', '', S, flags=re.S)):
    bad += 1; print('sorry IN Solution.lean')
print('definitions block', len(block(C).split('\n')), 'lines; theorems', len(tc))
print('FINAL ok' if bad == 0 else 'FINAL FAIL (%d)' % bad)
