# Joint verdict of an earlier run (pass 1, pass 2 with some pieces left open) and of a third pass that treats exactly the open pieces. Standard library only.
# usage: join3.py open DIR FAMILY SHARES PARTS FILE   writes the open pieces;   join3.py verdict DIR FAMILY SHARES PARTS DIR3 PARTS3
import sys, os, re
a = sys.argv[1:]; sys.argv = ['lists', 'none']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import lists
def second(d, P, left):                         # pieces closed and pieces open in pass 2; every part must have ended
    done = []; opn = []
    for i in range(P):
        X = lists.read(d, 'pieces_%d.txt' % i, left); r = [x for x in X if x.startswith('RESULT')]
        p = [tuple(map(int, x.split()[1:4])) for x in X if x.startswith('PIECE ')]; o = [tuple(map(int, x.split()[1:4])) for x in X if x.startswith('OPEN ')]
        m = re.match(r'RESULT pieces %d of %d (PASSED|OPEN): (\d+) pieces, (\d+) open, ' % (i, P), r[0]) if len(r) == 1 else None
        if not m or int(m.group(2)) != len(p) + len(o) or int(m.group(3)) != len(o): left.append('pass 2, part %d is not complete' % i)
        done += p; opn += o
    return done, opn
d, fam, M, P = a[1], a[2], int(a[3]), int(a[4]); left = []; L = lists.make(fam); todo, n, b = lists.pass1(d, L, M, left)
if ''.join('%d %d\n' % t for t in todo) != ''.join(lists.read(d, 'todo.txt', left)[i] + '\n' for i in range(len(lists.read(d, 'todo.txt', [])))): left.append('todo.txt is not the list of the TODO cells')
done, opn = second(d, P, left)
if a[0] == 'open':
    open(a[5], 'w').write(''.join('%d %d %d\n' % t for t in sorted(opn)))
    for x in left[:20]: print('LEFT', x)
    print('RESULT open pieces %s: %d closed, %d open, in %d cells' % ('OPEN' if left else 'COMPLETE', len(done), len(opn), len({t[:2] for t in opn}))); sys.exit(bool(left))
third = []
for j in range(int(a[6])):
    X = lists.read(a[5], 'third_%d.txt' % j, left); r = [x for x in X if x.startswith('RESULT')]; p = [tuple(map(int, x.split()[1:4])) for x in X if x.startswith('PIECE ')]
    m = re.match(r'RESULT some %d of %d PASSED: (\d+) pieces, 0 open, ' % (j, int(a[6])), r[0]) if len(r) == 1 else None
    if not m or int(m.group(1)) != len(p): left.append('pass 3, part %d: %s' % (j, r[0][:80] if r else 'no result'))
    for x in X:
        if x.startswith('OPEN '): left.append('piece %s is open' % ' '.join(x.split()[1:4]))
    third += p
if sorted(third) != sorted(opn): left.append('pass 3 has not treated exactly the open pieces of pass 2')
if sorted(done + third) != sorted((k, t, i) for k, t in todo for i in range(64)): left.append('the pieces of the TODO cells are not each closed exactly once')
for x in left[:40]: print('LEFT', x)
print('RESULT family %s %s: %d lines, %d cells, %d closed in pass 1, %d cells in pass 2: %d pieces closed in pass 2, %d in pass 3, %d faults' % (fam, 'OPEN' if left else 'ALL CLOSED', len(L), n, n - len(todo), len(todo), len(done), len(third), len(left))); sys.exit(bool(left))
