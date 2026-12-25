#!/bin/bash
# usage: programs/third.sh test | run DIR SHARES PARTS     (DIR: share_*.txt, pieces_*.txt and todo.txt of the earlier run; family 0). One RESULT line at the end; exit code 1 if anything is wrong or open.
cd "$(dirname "$0")/.." || exit 1
mkdir -p out; open=""; note() { open="$open; $1"; }; fin() { if [ -z "$open" ]; then echo "RESULT $1 PASSED"; exit 0; fi; echo "RESULT $1 OPEN: ${open#; }"; exit 1; }
say() { sed 's/^RESULT/ended:/' "$1" | tail -n 4 | cut -c1-260; }
c++ -O2 -frounding-math -ffp-contract=off -std=c++17 -w -o out/cover programs/boxes.cpp || note compilation
case "$1" in
  test)
    for x in "15 25275 0" "15 29164 17" "15 30460 9" "65 26572 16" "65 29161 24"; do echo "$x"; done > out/five.txt
    out/cover some 0 1 list0.txt out/five.txt 60 > out/a.txt || note "five pieces, all tests"; say out/a.txt
    out/cover some 0 1 list0.txt out/five.txt 60 3 > out/a.txt || note "five pieces, mode 3"; echo "    mode 3 (three inequalities and the last test left out), must close:"; say out/a.txt
    head -n 1 out/five.txt > out/one.txt; if out/cover some 0 1 list0.txt out/one.txt 30 6 > out/a.txt; then note "mode 6 must stay open"; fi; echo "    mode 6 (one more inequality left out), must stay open:"; say out/a.txt
    w=out/c3; rm -rf $w; mkdir -p $w/d $w/t                                  # the joint verdict on a small list
    for i in 0 1; do out/cover share $i 2 listT.txt 0.0005 600 > $w/d/share_$i.txt; done; python3 programs/lists.py collect $w/d listT.txt T 2 $w/d/todo.txt > out/b.txt || note "small list"; say out/b.txt
    for i in 0 1; do out/cover pieces $i 2 listT.txt $w/d/todo.txt 0.02 > $w/d/pieces_$i.txt; done                     # far too little time: some pieces stay open
    python3 programs/join3.py open $w/d T 2 2 $w/o.txt > out/b.txt || note "list of open pieces"; say out/b.txt; [ -s $w/o.txt ] || note "nothing was open, so pass 3 was not tested"
    for i in 0 1; do out/cover some $i 2 listT.txt $w/o.txt 600 > $w/t/third_$i.txt || note "small list, part $i"; done
    python3 programs/join3.py verdict $w/d T 2 2 $w/t 2 > out/b.txt || note "joint verdict"; say out/b.txt
    bad() { rm -rf out/bad; cp -r $w out/bad; (cd out/bad && eval "$2"); if python3 programs/join3.py verdict out/bad/d T 2 2 out/bad/t 2 > out/b.txt; then note "not noticed: $1"; echo "    NOT NOTICED: $1"; else echo "    rejected, as it must be: $1"; fi; }
    bad "one piece of pass 3 removed" "sed -i.b 1d t/third_0.txt"; bad "one piece of pass 3 open" "sed -i.b '1s/^PIECE/OPEN/' t/third_1.txt"; bad "one piece of pass 3 twice" "sed -n 1p t/third_0.txt >> t/third_1.txt"
    bad "one open piece of pass 2 removed" "f=\$(grep -l '^OPEN' d/pieces_*.txt | head -n 1); n=\$(grep -n -m1 '^OPEN' \$f | cut -d: -f1); sed -i.b \"\${n}d\" \$f"; bad "a part of pass 2 missing" "rm d/pieces_1.txt"; bad "a share of pass 1 missing" "rm d/share_1.txt"
    fin "test of pass 3" ;;
  run)
    d=$2; mkdir -p out/t3; python3 programs/join3.py open "$d" 0 "$3" "$4" out/open3.txt > out/b.txt || note "list of open pieces"; say out/b.txt
    pids=(); for i in 0 1 2 3; do out/cover some $i 4 list0.txt out/open3.txt 3000 > out/t3/third_$i.txt & pids+=($!); done; for p in "${pids[@]}"; do wait "$p" || note "a part of pass 3"; done; for i in 0 1 2 3; do say out/t3/third_$i.txt; done
    python3 programs/join3.py verdict "$d" 0 "$3" "$4" out/t3 4 > out/verdict3.txt || note "joint verdict"; tail -n 41 out/verdict3.txt | sed 's/^RESULT/ended:/'; grep -q 'ALL CLOSED' out/verdict3.txt || note "not all closed"
    fin "family 0, pass 3 and joint verdict" ;;
  *) echo "RESULT unknown job"; exit 1 ;;
esac
