# The complete list of lines, the list of cells left by pass 1, and the joint verdict. Standard library only.
# A line: chart, two signs, a third sign, family (0: sixth variable in [-512,512]; 3: sixth variable +-1/k, 0 <= k <= 1/512), sign in family 3, grid G. A line has G^6 cells. Family T: a small list for the test of the whole chain.
# usage: lists.py make FAMILY | check FILE FAMILY | collect DIR FILE FAMILY SHARES TODO | verdict DIR FILE FAMILY SHARES TODO PARTS | jobs TODO
import sys, os, re
def signs(c): return [(1, 1)] if c in (0, 5) else [(1, 1), (1, -1)] if c in (1, 6) else [(1, 1), (-1, 1)] if c in (2, 3, 4, 7, 8, 9, 10, 11, 12, 13) else [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def make(fam):
    if fam == 'T': return [(c, 1, 1, 1, 0, 1, 2) for c in (2, 4, 10, 17)]
    if fam == '0': return [(c, p, q, e, 0, 1, 6) for e in (1, -1) for c in range(20) for p, q in signs(c)]
    return [(c, p, q, e, 3, d, 4) for e in (1, -1) for d in (1, -1) for c in range(20) for p, q in signs(c)]
def text(L): return ''.join(' '.join(map(str, l)) + '\n' for l in L)
def read(d, name, left):
    try: return open(os.path.join(d, name)).read().splitlines()
    except OSError: left.append(name + ' is missing'); return []
def pass1(d, L, M, left):                       # every cell of the list is either closed in one share or written as TODO; returns the TODO cells
    cells = [0] * len(L); todo = []; boxes = 0
    for i in range(M):
        X = read(d, 'share_%d.txt' % i, left); r = [x for x in X if x.startswith('RESULT')]; n = [x.split() for x in X if x.startswith('LINE ')]; t = [tuple(map(int, x.split()[1:])) for x in X if x.startswith('TODO ')]
        m = re.match(r'RESULT share %d of %d DONE: %d lines, (\d+) cells, (\d+) todo, ' % (i, M, len(L)), r[0]) if len(r) == 1 else None
        if not m or len(n) != len(L): left.append('share %d is not complete' % i); continue
        if len(t) != int(m.group(2)) or sum(int(w[10]) for w in n) != int(m.group(1)): left.append('share %d: numbers do not agree' % i)
        for k, w in enumerate(n):
            if [int(float(x)) for x in w[1:9]] != [k + 1] + list(L[k]) or w[9] != 'cells' or w[11] != 'todo' or int(w[12]) != sum(1 for a in t if a[0] == k + 1): left.append('share %d line %d: %s' % (i, k + 1, ' '.join(w)[:80]))
            cells[k] += int(w[10]); boxes += int(w[14])
        todo += t
    for k, l in enumerate(L):
        if cells[k] != l[6] ** 6: left.append('line %d: %d cells of %d' % (k + 1, cells[k], l[6] ** 6))
    if len(set(todo)) != len(todo): left.append('a cell stands twice in the TODO lines')
    if any(not (1 <= k <= len(L) and 0 <= t < L[k - 1][6] ** 6) for k, t in todo): left.append('a TODO cell that does not exist')
    return sorted(todo), sum(cells), boxes
def pass2(d, todo, P, left):                    # each of the 64 pieces of each TODO cell is closed exactly once
    done = {}; boxes = 0
    for i in range(P):
        X = read(d, 'pieces_%d.txt' % i, left); r = [x for x in X if x.startswith('RESULT')]
        if len(r) != 1 or not re.match(r'RESULT pieces %d of %d PASSED: \d+ pieces, 0 open, ' % (i, P), r[0]): left.append('part %d: %s' % (i, r[0][:80] if r else 'no result'))
        for x in X:
            w = x.split()
            if x.startswith('PIECE '): a = tuple(map(int, w[1:4])); done[a] = done.get(a, 0) + 1; boxes += int(w[5])
            elif x.startswith('OPEN '): left.append('piece %s is open' % ' '.join(w[1:4]))
    want = {(k, t, i) for k, t in todo for i in range(64)}
    if set(done) != want: left.append('%d pieces are missing, %d are too many' % (len(want - set(done)), len(set(done) - want)))
    if any(v != 1 for v in done.values()): left.append('a piece stands twice')
    return len(want), boxes
a = sys.argv[1:]
if a[0] == 'make': sys.stdout.write(text(make(a[1])))
elif a[0] == 'check':
    ok = open(a[1]).read() == text(make(a[2])); print('RESULT list %s %s: %d lines, %d cells' % (a[1], 'PASSED' if ok else 'OPEN', len(make(a[2])), sum(l[6] ** 6 for l in make(a[2])))); sys.exit(not ok)
elif a[0] == 'jobs':                            # numbers of the jobs of pass 2: four parts each, at most 250 jobs
    n = 64 * len(open(a[1]).read().split()) // 2; print(min(250, max(1, (n + 255) // 256)))
elif a[0] in ('collect', 'verdict'):
    d, name, fam, M = a[1], a[2], a[3], int(a[4]); L = make(fam); left = []
    if open(name).read() != text(L): left.append('the list is not the complete list')
    todo, n, b = pass1(d, L, M, left)
    if a[0] == 'collect':
        open(a[5], 'w').write(''.join('%d %d\n' % t for t in todo))
        for x in left[:40]: print('LEFT', x)
        print('RESULT pass 1 %s: %d shares, %d lines, %d cells, %d closed, %d for pass 2, %d boxes' % ('OPEN' if left else 'COMPLETE', M, len(L), n, n - len(todo), len(todo), b)); sys.exit(bool(left))
    if open(a[5]).read() != ''.join('%d %d\n' % t for t in todo): left.append('the list for pass 2 is not the list of the TODO cells')
    m, c = pass2(d, todo, int(a[6]), left)
    for x in left[:40]: print('LEFT', x)
    print('RESULT family %s %s: %d lines, %d cells, %d closed in pass 1, %d in pass 2 by %d pieces, %d and %d boxes, %d faults' % (fam, 'OPEN' if left else 'ALL CLOSED', len(L), n, n - len(todo), len(todo), m, b, c, len(left))); sys.exit(bool(left))
