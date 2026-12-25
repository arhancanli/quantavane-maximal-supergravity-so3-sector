#!/bin/bash
# usage: programs/pass.sh same | test | open DIR | third I M | left M3 | fourth I M4 | verdict M3 M4 RESULTS...
# Every job prints the checksums of the program and the lists, and exactly one line that begins with RESULT; exit code 1 if anything is wrong. Only the job verdict says that all is closed.
cd "$(dirname "$0")/.." || exit 1
mkdir -p out; open=""; note() { open="$open; $1"; }; export PYTHONDONTWRITEBYTECODE=1
SEC3=${SEC3:-16000}; SEC4=${SEC4:-16000}; S1=80; P2=536; FAM=3; LIST=list3.txt           # seconds for a process in pass 3 and in pass 4; shares of pass 1 and parts of pass 2 in the earlier run
fin() { if [ -z "$open" ]; then echo "RESULT $1 PASSED"; exit 0; fi; echo "RESULT $1 OPEN: ${open#; }"; exit 1; }
say() { sed 's/^RESULT/ended:/' "$1" | tail -n "${2:-4}" | cut -c1-300; }
sum() { python3 -c "import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], 'rb').read()).hexdigest())" "$1"; }
head_() { echo "cover.cpp $(sum programs/cover.cpp) sub.cpp $(sum programs/sub.cpp) list $(sum "$1") items"; }
sums() { while read -r s f; do t=$(sum "$f"); echo "sha256 $t $f"; [ "$s" = "$t" ] || note "checksum $f"; done < sums.txt; [ "$(grep -c . sums.txt)" -eq 11 ] || note "sums.txt"; }
comp() { c++ -O2 -ffp-contract=off -std=c++17 -o "out/$1" "programs/$1.cpp" 2> out/compile.txt || { tail -n 20 out/compile.txt; note "compilation $1"; }; }
part() { { echo "MADE WITH $(head_ "$4") $(sum "$5")"; out/sub "$2" "$3" "$4" "$5" "$6"; } > "$7/$1_$2.txt"; }  # name, I, M, list, items, seconds, directory
four() { # name, job I of M, items, seconds: four processes, parts 4I .. 4I+3 of 4M; exit code 1 of the program (items left open) is no fault here
  local k n p pids=() rc; [[ "$2" =~ ^[0-9]+$ && "$3" =~ ^[0-9]+$ && $2 -lt $3 ]] || { echo "RESULT $1 OPEN: number"; exit 1; }
  echo "sha256 $(sum "$4") items"; mkdir -p "out/$1"; for k in 0 1 2 3; do n=$((4 * $2 + k)); part "$1" $n $((4 * $3)) "$LIST" "$4" "$5" "out/$1" & pids+=($!); done
  for p in "${pids[@]}"; do wait "$p"; rc=$?; [ $rc -le 1 ] || note "exit code $rc"; done
  for k in 0 1 2 3; do n=$((4 * $2 + k)); say "out/$1/$1_$n.txt" 1; [ "$(grep -c '^RESULT sub' "out/$1/$1_$n.txt")" -eq 1 ] || note "part $n has no last line"; grep '^OPEN' "out/$1/$1_$n.txt"; done; }
sums
case "$1" in
  same)  # the earlier run EARLIER belongs to the commit COMMIT, and that commit has the same program and the same list of lines
    r=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$EARLIER" --jq .head_sha); echo "run $EARLIER: commit $r"; [ "$r" = "$COMMIT" ] || note "commit of the earlier run"
    git fetch -q --no-tags --depth=1 origin "$COMMIT" || note fetch
    for f in programs/cover.cpp programs/lists.py list3.txt; do if git show "$COMMIT:$f" | cmp - "$f"; then echo "    same bytes: $f"; else note "$f is not the file of the earlier run"; fi; done
    [ "$(git show "$COMMIT:family.txt" | tr -d ' \n')" = "$FAM" ] || note family; [ "$(git show "$COMMIT:shares.txt" | tr -d ' \n')" = $((S1 / 4)) ] || note shares
    git show "$COMMIT:programs/ci.sh" | grep -E '^compile|^CELL' || note "ci.sh of the earlier run"
    fin "the earlier run has the same program" ;;
  test)
    comp cover; comp sub; w=out/small; rm -rf $w; mkdir -p $w/d $w/t3 $w/t4; H=$(head_ listT.txt)
    echo "### six of the open pieces: one box each"; grep -E ' (331|1355|431|1439|2495) ' known_open.txt | grep -v '^172 1439' > out/six.txt; out/sub 0 1 $LIST out/six.txt 600 > out/a.txt || note "six pieces"; say out/a.txt 7
    echo "### the whole chain on a small list; some closed boxes are called open afterwards, so that passes 3 and 4 have work"
    for i in 0 1; do out/cover share $i 2 listT.txt 0.0005 600 > $w/d/share_$i.txt; done; python3 programs/lists.py collect $w/d listT.txt T 2 $w/d/todo.txt > out/b.txt || note "small list, pass 1"; say out/b.txt
    for i in 0 1; do out/cover pieces $i 2 listT.txt $w/d/todo.txt 900 > $w/d/pieces_$i.txt || note "small list, pass 2"; python3 programs/spoil.py declare $w/d/pieces_$i.txt $((i + 1)) || note declare; done
    python3 programs/join4.py open $w/d T 2 2 - $w/items3.txt > out/b.txt || note "small list, open pieces"; say out/b.txt
    for i in 0 1; do part third $i 2 listT.txt $w/items3.txt 600 $w/t3 || note "small list, pass 3"; done; w2=out/small2; rm -rf $w2; cp -r $w $w2
    for i in 0 1; do python3 programs/spoil.py declare $w/t3/third_$i.txt 1 || note declare; done
    python3 programs/join4.py left $w/items3.txt $w/t3 2 "$H" $w/items4.txt > out/b.txt || note "small list, list of pass 4"; say out/b.txt
    for i in 0 1; do part fourth $i 2 listT.txt $w/items4.txt 600 $w/t4 || note "small list, pass 4"; done
    verd() { python3 programs/join4.py verdict "$1/d" T 2 2 - "$1/t3" 2 "$1/t4" 2 "$H" > out/b.txt; }
    verd $w || note "small list, joint verdict"; say out/b.txt; grep -q 'ALL CLOSED.* 0 faults' out/b.txt || note "small list, last line"
    echo "### the same when pass 3 has closed everything: pass 4 has no items"
    python3 programs/join4.py left $w2/items3.txt $w2/t3 2 "$H" $w2/items4.txt > out/b.txt || note "no items, list of pass 4"; say out/b.txt; [ -s $w2/items4.txt ] && note "no items, but a list"; [ "$(python3 programs/join4.py jobs $w2/items4.txt 16 60)" = 1 ] || note "no items, number of jobs"
    for i in 0 1; do part fourth $i 2 listT.txt $w2/items4.txt 600 $w2/t4 || note "no items, pass 4"; done; verd $w2 || note "no items, joint verdict"; say out/b.txt; grep -q 'ALL CLOSED.* 0 faults' out/b.txt || note "no items, last line"
    echo "### no time: every item must be written as open"; if part third 0 1 listT.txt $w/items3.txt 0 out; then note "no time, but no open item"; fi; say out/third_0.txt 1; [ "$(grep -c '^OPEN' out/third_0.txt)" -eq 192 ] || note "no time: open items"
    echo "### damaged files"
    bad() { # title, command that spoils a copy, words that must stand in a LEFT line
      rm -rf out/bad; cp -r $w out/bad; (cd out/bad && eval "$2") > out/e.txt || note "damage: $1"; if verd out/bad; then note "not noticed: $1"; echo "    NOT NOTICED: $1"; elif grep '^LEFT' out/b.txt | grep -q "$3"; then echo "    rejected, as it must be: $1 ($(grep "$3" out/b.txt | head -n 1 | cut -c1-110))"; else note "other reason: $1"; echo "    OTHER REASON: $1"; say out/b.txt; fi; }
    sp="python3 ../../programs/spoil.py"
    bad "cell numbers shifted between two shares" "$sp shift d" "share 0: the numbers of cells are not those"
    bad "one TODO cell replaced by a cell of another share, list for pass 2 made from it" "$sp digit d T 2 && python3 ../../programs/lists.py collect d ../../listT.txt T 2 d/todo.txt" "share 0: a TODO cell that does not belong here"
    bad "a share of pass 1 missing" "rm d/share_1.txt" "share_1.txt is missing"
    bad "a part of pass 2 missing" "rm d/pieces_1.txt" "pieces_1.txt is missing"
    bad "one number of a piece of pass 2 changed" "awk 'NR == 1 { \$4 = (\$4 + 1) % 64 } 1' d/pieces_0.txt > x && mv x d/pieces_0.txt" "pass 2, part 0 has not the pieces"
    bad "one item of pass 3 removed" "sed -i.b 3d t3/third_0.txt" "third, part 0"
    bad "one item of pass 3 twice" "sed -n 3p t3/third_0.txt >> t3/third_1.txt" "third, part 1"
    bad "an open item of pass 3 called closed" "sed -i.b 's/^OPEN /PIECE /; s/OPEN: \\(.*\\), 1 open/PASSED: \\1, 0 open/' t3/third_0.txt" "fourth, part 0: other program, list or items"
    bad "one item of pass 4 open, last line fits" "$sp declare t4/fourth_1.txt 1" "^LEFT item .* is open"
    bad "one item of pass 4 open, last line does not fit" "sed -i.b '2s/^PIECE/OPEN/' t4/fourth_1.txt" "fourth, part 1 is not complete"
    bad "a part of pass 4 missing" "rm t4/fourth_0.txt" "fourth_0.txt is missing"
    bad "a file of pass 3 made with another program" "sed -i.b '1s/cover.cpp ./cover.cpp x/' t3/third_1.txt" "third, part 1: other program"
    bad "a file of pass 4 made with the last test left out" "sed -i.b 's/ mode 0 / mode 1 /' t4/fourth_0.txt" "fourth, part 0 is not complete"
    fin "test of passes 3 and 4" ;;
  open) python3 programs/join4.py open "$2" $FAM $S1 $P2 known_open.txt out/items3.txt > out/open.txt || note "files of the earlier run"; say out/open.txt 45; cat out/items3.txt | cut -d' ' -f1-3 | uniq; fin "list of the open pieces" ;;
  third) comp sub; four third "$2" "$3" items/items3.txt "$SEC3"; fin "pass 3, job $2 of $3" ;;
  left) python3 programs/join4.py left items/items3.txt third $((4 * $2)) "$(head_ $LIST)" out/items4.txt > out/left.txt || note "pass 3"; say out/left.txt 45; fin "list for pass 4" ;;
  fourth) comp sub; four fourth "$2" "$3" items/items4.txt "$SEC4"; ! grep -h '^OPEN' out/fourth/*.txt > /dev/null || note "items left open"; fin "pass 4, job $2 of $3" ;;
  verdict)
    M3=$2; M4=$3; shift 3; for r in "$@"; do echo "job result: $r"; [ "$r" = success ] || note "$r"; done; [ $# -eq 4 ] || note "number of results"
    python3 programs/join4.py verdict all $FAM $S1 $P2 known_open.txt third $((4 * M3)) fourth $((4 * M4)) "$(head_ $LIST)" > out/verdict4.txt || note "joint verdict"; say out/verdict4.txt 41; grep -q '^RESULT family 3 ALL CLOSED: .* 0 faults$' out/verdict4.txt || note "not all closed"
    fin "family 3, passes 1 to 4 and joint verdict" ;;
  *) echo "RESULT unknown job"; exit 1 ;;
esac
