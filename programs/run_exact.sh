#!/bin/bash
# Exact checks: potential_exact.py, exact_programs.cpp (with both versions of the second program), and copies of the first program with one changed constant, which must be rejected.
# usage: programs/run_exact.sh [SEED]      PYTHON=... chooses the interpreter (python-flint is needed). Exit code 1 if anything is open.
cd "$(dirname "$0")" || exit 1; SEED=${1:-20261225}; PYTHON=${PYTHON:-python3}; OUT=${OUT:-out}; mkdir -p "$OUT"; bad=0
C="c++ -O1 -std=c++17 -ffp-contract=off -w"
$PYTHON potential_exact.py "$SEED" || bad=1
$C -o "$OUT/exact" exact_programs.cpp && "$OUT/exact" second "$SEED" || bad=1
echo "### the same with the lists and the program of pass 3 (second_pass_3)"
$C -DSECOND='"second_pass_3/programs/boxes.cpp"' -o "$OUT/exact3" exact_programs.cpp && "$OUT/exact3" second_pass_3 "$SEED" || bad=1
n=0; m=0
change() { # name, old text, new text: the old text must occur in cover.cpp; the copy must be rejected, and only its own comparison
  n=$((n+1)); $PYTHON - "$2" "$3" "$OUT/changed.cpp" <<'P' || { bad=1; return; }
import sys
s = open('first/programs/cover.cpp').read(); a, b, f = sys.argv[1:]
if s.count(a) < 1: print('text not found:', a); sys.exit(1)
i = s.index(a); open(f, 'w').write(s[:i]+b+s[i+len(a):])
P
  $C -DFIRST="\"$OUT/changed.cpp\"" -o "$OUT/changed" exact_programs.cpp || { bad=1; return; }
  if "$OUT/changed" second "$SEED" quick > "$OUT/changed.txt"; then echo "    NOT NOTICED: $1"; bad=1; else
    if grep -q '^RESULT first program.*OPEN' "$OUT/changed.txt" && grep -q '^RESULT second program.*PASSED' "$OUT/changed.txt"; then m=$((m+1)); echo "    rejected, as it must be: $1"; else echo "    WRONG REASON: $1"; bad=1; fi; fi; }
change "charts 0 to 10 and 14 to 19, family 0: 52 -> 53" "3.*a2-52.*(l2*sq(I1))" "3.*a2-53.*(l2*sq(I1))"
change "charts 11 to 13, family 0: 264 -> 265" "264.*pn" "265.*pn"
change "family 3: 216 -> 217 in the test of the derivative" "-216.*(ee*(o.ebk*r))" "-217.*(ee*(o.ebk*r))"
change "family 3, charts 11 to 13: 108 -> 109" "o.cf=108.*(a*B1)" "o.cf=109.*(a*B1)"
[ $m -eq 4 ] && echo "RESULT control: four changed copies of cover.cpp PASSED 4 of 4 rejected" || { echo "RESULT control: four changed copies of cover.cpp OPEN"; bad=1; }
[ $bad -eq 0 ] && echo "RESULT all exact checks PASSED" || echo "RESULT all exact checks OPEN"; exit $bad
