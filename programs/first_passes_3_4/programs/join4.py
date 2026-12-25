# Joint verdict of an earlier run (pass 1, and pass 2 with some pieces left open), of pass 3 (every open piece in 64 parts) and of pass 4 (every part that pass 3 has left open in 64 parts again). Standard library only.
# usage: join4.py open DIR FAMILY SHARES PARTS KNOWN ITEMS3       checks the files of the earlier run, writes the list of pass 3
#        join4.py left ITEMS3 DIR3 PARTS3 HEAD ITEMS4              checks the files of pass 3, writes the list of pass 4
#        join4.py verdict DIR FAMILY SHARES PARTS KNOWN DIR3 PARTS3 DIR4 PARTS4 HEAD
#        join4.py jobs ITEMS EACH MOST                             number of jobs for EACH items per job, at most MOST
# HEAD: the checksums of the program and of the list of lines; every file of pass 3 and pass 4 must begin with them and with the checksum of its list of items.
import sys, os, re, hashlib
a = sys.argv[1:]; sys.argv = ['lists', 'none']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode = True; import lists
H = 2654435761; W = 2 ** 32
def text(items): return ''.join(' '.join(map(str, x)) + '\n' for x in items)
def split(items): return [x + (j,) for x in items for j in range(64)]
def shares(d, L, M, left):                      # pass 1, share by share: the rule of cover.cpp (mode share) says which cells a share must have
    n = [[0] * M for l in L]
    for k, l in enumerate(L):
        for t in range(l[6] ** 6): n[k][((t * H + (k + 1) * 40503) % W) * M // W] += 1
    for i in range(M):
        X = lists.read(d, 'share_%d.txt' % i, left); T = [tuple(map(int, x.split()[1:])) for x in X if x.startswith('TODO ')]; N = [x.split() for x in X if x.startswith('LINE ')]; R = [x for x in X if x.startswith('RESULT')]
        if [(int(w[1]), int(w[10])) for w in N] != [(k + 1, n[k][i]) for k in range(len(L))]: left.append('share %d: the numbers of cells are not those of the rule' % i)
        if any(((t * H + k * 40503) % W) * M // W != i for k, t in T) or T != sorted(set(T)): left.append('share %d: a TODO cell that does not belong here' % i)
        if len(X) != len(T) + len(N) + len(R) or not R or ' %d boxes, ' % sum(int(w[14]) for w in N) not in R[0]: left.append('share %d: other lines or another number of boxes' % i)
def second(d, todo, P, left):                   # pass 2, part by part: exactly the pieces of the rule, in the order of the rule, each closed or open
    want = [t + (i,) for t in todo for i in range(64)]; done = []; opn = []
    for i in range(P):
        X = lists.read(d, 'pieces_%d.txt' % i, left); Y = [x.split() for x in X if x.startswith(('PIECE ', 'OPEN '))]; R = [x for x in X if x.startswith('RESULT')]; o = [tuple(map(int, w[1:4])) for w in Y if w[0] == 'OPEN']
        m = re.match(r'RESULT pieces %d of %d (PASSED|OPEN): (\d+) pieces, (\d+) open, (\d+) boxes, ' % (i, P), R[0]) if len(R) == 1 else None
        if not m or len(X) != len(Y) + 1 or [int(m.group(2)), int(m.group(3)), int(m.group(4)), m.group(1)] != [len(Y), len(o), sum(int(w[5]) for w in Y), 'OPEN' if o else 'PASSED']: left.append('pass 2, part %d is not complete' % i)
        if [tuple(map(int, w[1:4])) for w in Y] != want[i::P]: left.append('pass 2, part %d has not the pieces of the rule' % i)
        done += [tuple(map(int, w[1:4])) for w in Y if w[0] == 'PIECE']; opn += o
    return done, sorted(opn)
def later(d, name, items, M, head, left):       # pass 3 or 4, part by part: head lines, exactly the items of the rule, in order, each closed or open
    done = []; opn = []; boxes = 0; h = 'MADE WITH %s %s' % (head, hashlib.sha256(text(items).encode()).hexdigest()); part = [[] for i in range(M)]
    for n, x in enumerate(items): part[((n * H) % W) * M // W].append(x)
    for i in range(M):
        X = lists.read(d, '%s_%d.txt' % (name, i), left); Y = [(x.split()[0], tuple(map(int, x.split(' boxes ')[0].split()[1:])), int(x.split(' boxes ')[1].split()[0])) for x in X if x.startswith(('PIECE ', 'OPEN '))]; o = [y[1] for y in Y if y[0] == 'OPEN']
        r = 'RESULT sub %d of %d mode 0 %s: %d items, %d open, %d boxes, ' % (i, M, 'OPEN' if o else 'PASSED', len(Y), len(o), sum(y[2] for y in Y))
        if not X or X[0] != h: left.append('%s, part %d: other program, list or items' % (name, i))
        if len(X) != len(Y) + 2 or not X[-1].startswith(r): left.append('%s, part %d is not complete' % (name, i))
        if [y[1] for y in Y] != part[i]: left.append('%s, part %d has not the items of the rule' % (name, i))
        done += [y[1] for y in Y if y[0] == 'PIECE']; opn += o; boxes += sum(y[2] for y in Y)
    return done, sorted(opn), boxes
def earlier(d, fam, M, P, known, left):
    L = lists.make(fam); todo, n, b = lists.pass1(d, L, M, left); shares(d, L, M, left)
    if '\n'.join(lists.read(d, 'todo.txt', left)) != '\n'.join('%d %d' % t for t in todo): left.append('todo.txt is not the list of the TODO cells')
    done, opn = second(d, todo, P, left)
    if known != '-':                            # the open pieces that the printed log of the earlier run names
        for x in open(known).read().splitlines():
            if tuple(map(int, x.split())) not in opn: left.append('piece %s was open in the log of the earlier run and is not open here' % x)
    return L, todo, n, done, opn
def end(left, line):
    for x in left[:40]: print('LEFT', x)
    print('RESULT ' + line % ('OPEN' if left else 'COMPLETE')); sys.exit(bool(left))
left = []
if a[0] == 'jobs': n = len(open(a[1]).read().splitlines()); print(min(int(a[3]), max(1, -(-n // int(a[2]))))); sys.exit(0)
if a[0] == 'open':
    L, todo, n, done, opn = earlier(a[1], a[2], int(a[3]), int(a[4]), a[5], left); open(a[6], 'w').write(text(split(opn)))
    end(left, 'files of the earlier run %%s: %d cells, %d closed in pass 1, %d cells in pass 2: %d pieces closed, %d open, %d items for pass 3' % (n, n - len(todo), len(todo), len(done), len(opn), 64 * len(opn)))
if a[0] == 'left':
    I3 = [tuple(map(int, x.split())) for x in open(a[1])]; done, opn, b = later(a[2], 'third', I3, int(a[3]), a[4], left); open(a[5], 'w').write(text(split(opn)))
    end(left, 'pass 3 %%s: %d items, %d closed, %d open, %d boxes, %d items for pass 4' % (len(I3), len(done), len(opn), b, 64 * len(opn)))
if a[0] == 'verdict':                           # nothing is taken from the lists that the jobs have handed on: all of them are made again here
    L, todo, n, done, opn = earlier(a[1], a[2], int(a[3]), int(a[4]), a[5], left); head = a[10]
    d3, o3, b3 = later(a[6], 'third', split(opn), int(a[7]), head, left); d4, o4, b4 = later(a[8], 'fourth', split(o3), int(a[9]), head, left)
    for x in o4: left.append('item %s is open' % ' '.join(map(str, x)))
    c4 = {}; c3 = {}; c2 = {}                   # from below: a box counts as closed if it was closed itself or if each of its 64 halves was closed exactly once
    for x in d4: c4[x] = c4.get(x, 0) + 1
    for x in d3 + [x for x in o3 if all(c4.get(x + (j,), 0) == 1 for j in range(64))]: c3[x] = c3.get(x, 0) + 1
    for x in done + [x for x in opn if all(c3.get(x + (j,), 0) == 1 for j in range(64))]: c2[x] = c2.get(x, 0) + 1
    bad = [t for t in todo if any(c2.get(t + (i,), 0) != 1 for i in range(64))]
    for t in bad: left.append('cell %d %d is not closed' % t)
    if [len(c4), len(c3), len(c2)] != [64 * len(o3), 64 * len(opn), 64 * len(todo)]: left.append('boxes that are no halves of an open box, or missing ones')
    for x in left[:40]: print('LEFT', x)
    print('RESULT family %s %s: %d lines, %d cells, %d closed in pass 1, %d cells in pass 2: %d pieces closed in pass 2, %d pieces in passes 3 and 4 (%d and %d items, %d and %d boxes), %d faults' % (a[2], 'OPEN' if left else 'ALL CLOSED', len(L), n, n - len(todo), len(todo), len(done), len(opn), 64 * len(opn), 64 * len(o3), b3, b4, len(left))); sys.exit(bool(left))
sys.exit('unknown word')
