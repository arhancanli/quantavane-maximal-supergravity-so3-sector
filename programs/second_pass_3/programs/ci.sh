#!/bin/bash
# usage: programs/ci.sh test | first I M | collect M | second I M | verdict M P RESULTS...        the family (0 or 3) stands in family.txt
# Every job prints exactly one line that begins with RESULT and ends with exit code 1 if anything is wrong or open.
cd "$(dirname "$0")/.." || exit 1
mkdir -p out; open=""; FAM=$(tr -d ' \n' < family.txt); LIST="list$FAM.txt"
CELL=${CELL:-120}; ALL1=${ALL1:-15000}; ALL2=${ALL2:-18000}      # seconds: a cell in pass 1, a process in pass 1, a process in pass 2
note() { open="$open; $1"; }
compile() { c++ -O2 -frounding-math -ffp-contract=off -std=c++17 -w -o out/cover programs/boxes.cpp 2> out/compile.txt || { tail -n 20 out/compile.txt; note compilation; }; }
finish() { if [ -z "$open" ]; then echo "RESULT $1 PASSED"; exit 0; fi; echo "RESULT $1 OPEN: ${open#; }"; exit 1; }
points() { # file, mode, number of boxes that must stay open
  local r; r=$(out/cover points "$2" 100 < "points_$1.txt" | sed 's/^RESULT/ended:/'); echo "    $1: $r (must be $3)"; [ "$r" = "ended: points mode $2: 60 boxes, open $3" ] || note "points $1 mode $2"; }
say() { sed 's/^RESULT/ended:/' "$1" | head -n 12 | cut -c1-260; }
chain() { # the whole chain on a small list: two shares, a very short limit for a cell, two parts of pass 2, verdict; then sets with one fault, which must be rejected
  local w=out/chain; rm -rf $w; mkdir -p $w; python3 programs/lists.py make T | cmp - listT.txt || note "small list"
  for i in 0 1; do out/cover share $i 2 listT.txt 0.0005 600 > $w/share_$i.txt; done
  python3 programs/lists.py collect $w listT.txt T 2 $w/todo.txt > $w/c.txt || note "small list: pass 1"; say $w/c.txt
  [ -s $w/todo.txt ] || note "small list: nothing was left for pass 2, so pass 2 was not tested"
  for i in 0 1; do out/cover pieces $i 2 listT.txt $w/todo.txt 900 > $w/pieces_$i.txt || note "small list: part $i"; done
  python3 programs/lists.py verdict $w listT.txt T 2 $w/todo.txt 2 > $w/v.txt || note "small list: verdict"; say $w/v.txt
  bad() { # title, command that spoils a copy
    rm -rf out/bad; cp -r $w out/bad; (cd out/bad && eval "$2"); if python3 programs/lists.py verdict out/bad listT.txt T 2 out/bad/todo.txt 2 > out/b.txt; then note "not noticed: $1"; echo "    NOT NOTICED: $1"; else echo "    rejected, as it must be: $1"; fi; }
  bad "one piece removed" "sed -i.b '/^PIECE/{x;s/^/x/;/^x\$/{x;d;};x;}' pieces_0.txt"
  bad "one piece twice" "grep -m1 '^PIECE' pieces_0.txt >> pieces_1.txt"
  bad "one piece open" "sed -i.b '1,/^PIECE/s/^PIECE/OPEN/' pieces_1.txt"
  bad "one TODO line of pass 1 removed" "f=\$(grep -l '^TODO' share_*.txt | head -n 1); n=\$(grep -n -m1 '^TODO' \$f | cut -d: -f1); sed -i.b \"\${n}d\" \$f"
  bad "one line removed from the list for pass 2" "sed -i.b 1d todo.txt"
  bad "a share missing" "rm share_1.txt"
  bad "a part of pass 2 missing" "rm pieces_1.txt"
  bad "one cell too few" "sed -i.b '1,/^LINE/s/cells \\([0-9]*\\) todo/cells 1 todo/' share_0.txt"
}
case "$1" in
  test)
    case "$FAM" in 0|3) ;; *) note family;; esac
    python3 programs/lists.py check "$LIST" "$FAM" > out/list.txt || note list; say out/list.txt
    compile; out/cover arith > out/arith.txt || note arithmetic; say out/arith.txt
    echo "### small boxes around 180 stored solutions of the equations"
    echo "    mode 0: all tests"; points inside 0 0; points outside 0 0; points below 0 0
    echo "    mode 1: the last test left out, mode 2: with the wrong sign: solutions must not be lost"; points inside 1 60; points inside 2 60
    echo "    mode 3: three inequalities left out, mode 4: another one left out"; points inside 3 60; points outside 3 60; points below 4 60
    echo "    mode 5: one coefficient of the equations changed by 5 percent: the stored points are no solutions any more"; points inside 5 0
    echo "    mode 1 again, with the sixth variable replaced by its inverse"; ZC=0.5 points inside 1 60
    echo "### values at random points of random boxes must lie in the computed ranges"; for m in enclose enclose3; do out/cover $m 5 4000 > out/$m.txt || note "$m"; say out/$m.txt; done
    echo "### the whole chain on a small list"; chain
    finish test ;;
  first|second) # job I of M: four processes, parts 4I .. 4I+3 of 4M
    I=$2; M=$3; [[ "$I" =~ ^[0-9]+$ && "$M" =~ ^[0-9]+$ && $I -lt $M ]] || { echo "RESULT $1 OPEN: number"; exit 1; }
    compile; pids=(); n0=share; [ "$1" = second ] && n0=pieces
    for k in 0 1 2 3; do n=$((4 * I + k)); if [ "$1" = first ]; then out/cover share "$n" $((4 * M)) "$LIST" "$CELL" "$ALL1" > "out/share_$n.txt" 2>&1 & else out/cover pieces "$n" $((4 * M)) "$LIST" todo/todo.txt "$ALL2" > "out/pieces_$n.txt" 2>&1 & fi; pids+=($!); done
    for p in "${pids[@]}"; do wait "$p" || note "exit code"; done
    for k in 0 1 2 3; do f="out/${n0}_$((4 * I + k)).txt"; grep '^OPEN' "$f" | head -n 5; sed -n 's/^RESULT/ended:/p' "$f"; [ "$(grep -cE '^RESULT.*(DONE|PASSED)' "$f")" -eq 1 ] || note "part $((4 * I + k))"; done
    finish "$1 $I of $M" ;;
  collect)
    python3 programs/lists.py collect all1 "$LIST" "$FAM" $((4 * $2)) out/todo.txt > out/collect.txt || note "pass 1"; say out/collect.txt
    finish "collect family $FAM" ;;
  verdict)
    M=$2; P=$3; shift 3; for r in "$@"; do echo "job result: $r"; [ "$r" = success ] || note "$r"; done; [ $# -eq 4 ] || note "number of results"
    python3 programs/lists.py verdict all "$LIST" "$FAM" $((4 * M)) all/todo.txt $((4 * P)) > out/verdict.txt || note "family $FAM"; say out/verdict.txt; grep -q 'ALL CLOSED' out/verdict.txt || note "not all closed"
    finish "family $FAM, all lines and cells" ;;
  *) echo "RESULT unknown job"; exit 1 ;;
esac
