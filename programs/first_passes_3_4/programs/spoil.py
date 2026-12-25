# For the test only: changes stored files of the small list. usage: spoil.py declare FILE N | shift DIR | digit DIR FAMILY SHARES
import sys, os, re
a = sys.argv[1:]; sys.argv = ['lists', 'none']; sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import lists
def rd(f): return open(f).read().splitlines()
def wr(f, X): open(f, 'w').write('\n'.join(X) + '\n')
if a[0] == 'declare':                           # the first N closed boxes of a file are called open, and the last line is made to fit
    X = rd(a[1]); q = [i for i, x in enumerate(X) if x.startswith('PIECE ')][:int(a[2])]
    for i in q: X[i] = 'OPEN' + X[i][5:]
    o = sum(x.startswith('OPEN ') for x in X); X[-1] = re.sub(r', \d+ open', ', %d open' % o, X[-1].replace('PASSED', 'OPEN')); wr(a[1], X); print('    %s: %d boxes are called open for the test' % (a[1], o)); sys.exit(o == 0)
if a[0] == 'shift':                             # one cell of line 1 is moved from share 0 to share 1; all sums stay right
    for i, s in ((0, -1), (1, 1)):
        f = os.path.join(a[1], 'share_%d.txt' % i); X = rd(f)
        for j, x in enumerate(X):
            if x.startswith('LINE 1 '): w = x.split(); w[10] = str(int(w[10]) + s); X[j] = ' '.join(w)
            if x.startswith('RESULT'): X[j] = re.sub(r'(\d+) cells', lambda m: '%d cells' % (int(m.group(1)) + s), x)
        wr(f, X)
if a[0] == 'digit':                             # one TODO cell of share 0 is replaced by a closed cell of another share
    d, L, M = a[1], lists.make(a[2]), int(a[3]); T = {x for i in range(M) for x in rd(os.path.join(d, 'share_%d.txt' % i)) if x.startswith('TODO ')}; f = os.path.join(d, 'share_0.txt'); X = rd(f)
    for j, x in enumerate(X):
        if not x.startswith('TODO '): continue
        k = int(x.split()[1]); c = [t for t in range(L[k - 1][6] ** 6) if 'TODO %d %d' % (k, t) not in T and ((t * 2654435761 + k * 40503) % 2 ** 32) * M >> 32 != 0]
        if c: X[j] = 'TODO %d %d' % (k, c[0]); wr(f, X); print('    %s is written as %s' % (x, X[j])); sys.exit(0)
    sys.exit(1)
