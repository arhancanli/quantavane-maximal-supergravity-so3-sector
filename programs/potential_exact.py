#!/usr/bin/env python3
"""Exact checks of the potential, modulo a random prime of 61 bits.

Part A. The scalar potential of maximal supergravity in terms of the embedding tensor (56 x 56 matrices),
        V = (1/672) (X_MN^R X_PQ^S M^MP M^NQ M_RS + 7 X_MN^Q X_PQ^N M^MP),
        on the six scalars invariant under SO(3) x Z2 is the N = 1 potential of the superpotential printed by
        A. Guarino, arXiv:1508.05055, equations (46), (48), (49), (51) and Table I (with g = 1), for SO(8), SO(6,2), SO(4,4).
        For SO(4,4) also with the other choice of the Z2, p = q = (-2,2,-2,2), which is not in Table I.
Part B. That N = 1 potential is the three-label form of our paper (Theorem 5 and Lemma 6), with the N = 8 equation and the derivative in t.
Part C. Controls: one changed constant, and the comparison must fail.

Every comparison is an identity between rational functions with integer coefficients (and i, and a cube root of unity w).
It is tested at random points modulo a random prime p = 13 mod 24 with 2^60 < p < 2^61. If the identity were false, a test could still
pass by accident, with a probability of at most  deg/(p-1)  (Schwartz-Zippel; deg = degree of the numerator of the difference) plus
(4 height/60)/(number of such primes) (the prime could divide all coefficients; height = log2 of the sum of their absolute values).
The program computes bounds for deg and height by running the same formulas with a number type that carries only these two numbers.

usage: potential_exact.py [SEED]        needs python-flint for part A. Prints lines RESULT ... PASSED or OPEN; exit code 1 if anything is open.
"""
import itertools as it, math, random, sys, time
import flint
T0 = time.time(); SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 20261225; rnd = random.Random(SEED); bad = []
while True:
    P = rnd.randrange(2**60, 2**61); P += 13 - P % 24
    if flint.fmpz(P).is_prime(): break
NPR = 3e15                                            # number of primes = 13 mod 24 between 2^60 and 2^61: about 2^60/(8*42) = 3.4e15
IM = next(pow(g, (P-1)//4, P) for g in range(2, 99) if pow(g, (P-1)//2, P) == P-1)
W3 = next(pow(g, (P-1)//3, P) for g in range(2, 99) if pow(g, (P-1)//3, P) != 1)
assert IM*IM % P == P-1 and (W3*W3+W3+1) % P == 0
def say(name, ok, extra=''):
    print('RESULT %-66s %s %s' % (name, 'PASSED' if ok else 'OPEN', extra)); ok or bad.append(name)
# ---------------------------------------------------------------- numbers
class F:                                              # element of the field with P elements
    __slots__ = ('v',)
    def __init__(s, v): s.v = v % P
    def __add__(s, o): return NotImplemented if isinstance(o, J) else F(s.v+(o.v if isinstance(o, F) else o))
    __radd__ = __add__
    def __neg__(s): return F(-s.v)
    def __sub__(s, o): return NotImplemented if isinstance(o, J) else F(s.v-(o.v if isinstance(o, F) else o))
    def __rsub__(s, o): return F(o-s.v)
    def __mul__(s, o): return NotImplemented if isinstance(o, J) else F(s.v*(o.v if isinstance(o, F) else o))
    __rmul__ = __mul__
    def inv(s): assert s.v; return F(pow(s.v, -1, P))
def lg(k): return math.log2(abs(k)) if k else 0.
class B:                                              # bound: numerator (degree, log2 of the sum of |coefficients|), denominator the same
    __slots__ = ('n', 'd', 'a', 'b')
    def __init__(s, n=0, d=0, a=0., b=0.): s.n, s.d, s.a, s.b = n, d, a, b
    def __add__(s, o):
        if isinstance(o, J): return NotImplemented
        if not isinstance(o, B): o = B(0, 0, max(0., lg(o)))
        if s.d == o.d == 0 and s.b == o.b == 0: return B(max(s.n, o.n), 0, max(s.a, o.a)+1)
        return B(max(s.n+o.d, o.n+s.d), s.d+o.d, max(s.a+o.b, o.a+s.b)+1, s.b+o.b)
    __radd__ = __sub__ = __rsub__ = __add__
    def __neg__(s): return s
    def __mul__(s, o):
        if isinstance(o, J): return NotImplemented
        return B(s.n+o.n, s.d+o.d, s.a+o.a, s.b+o.b) if isinstance(o, B) else B(s.n, s.d, s.a+max(0., lg(o)), s.b)
    __rmul__ = __mul__
    def inv(s): return B(s.d, s.n, s.b, s.a)
class J:                                              # x + x' tau with tau^2 = 0, for the derivative in t
    __slots__ = ('x', 'y')
    def __init__(s, x, y): s.x, s.y = x, y
    def __add__(s, o): return J(s.x+o.x, s.y+o.y) if isinstance(o, J) else J(s.x+o, s.y)
    __radd__ = __add__
    def __neg__(s): return J(-s.x, -s.y)
    def __sub__(s, o): return s+(-o)
    def __rsub__(s, o): return (-s)+o
    def __mul__(s, o): return J(s.x*o.x, s.x*o.y+s.y*o.x) if isinstance(o, J) else J(s.x*o, s.y*o)
    __rmul__ = __mul__
    def inv(s): q = s.x.inv(); return J(q, -(s.y*q*q))
val = lambda z: z.x if isinstance(z, J) else z
def frac(n, d, like): return n*(like(0, 0, lg(d)).inv() if like is B else F(d).inv())
# ---------------------------------------------------------------- part A: 56 x 56 matrices
def mat(rows): return flint.nmod_mat(len(rows), len(rows[0]), [int(x) % P for r in rows for x in r], P)
pairs = list(it.combinations(range(8), 2)); pi = {q: i for i, q in enumerate(pairs)}
def sgn(p):
    p = list(p); s = 1
    for i in range(len(p)):
        while p[i] != i: j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s
def lam(L):                                           # element L of sl(8) on (x^ab, y_ab)
    T = [[0]*56 for _ in range(56)]
    for i, (a, b) in enumerate(pairs):
        for j, (c, d) in enumerate(pairs):
            v = L[a][c]*(b == d)-L[a][d]*(b == c)-L[b][c]*(a == d)+L[b][d]*(a == c); T[i][j] = v; T[28+j][28+i] = -v
    return T
def four(word):                                       # the generator t_abcd, indices 1..8
    q0 = [int(c)-1 for c in word]; q = sorted(q0); s = sgn([q.index(z) for z in q0]); rest = [i for i in range(8) if i not in q]; T = [[0]*56 for _ in range(56)]
    def put(q, r, c, v):
        for p in it.permutations(q):
            if p[0] < p[1] and p[2] < p[3]: T[r+pi[p[0], p[1]]][c+pi[p[2], p[3]]] += sgn([q.index(z) for z in p])*v
    put(q, 28, 0, s); put(rest, 0, 28, s*sgn(rest+q)); return T
total = lambda *A: [[sum(x) for x in zip(*r)] for r in zip(*A)]
E = [mat(total(*[four(w) for w in s.split()])) for s in ('1238 1458 1678', '8246', '2578 4738 6358')]      # g4, g5, g6 of (42)
E[0] = E[0].transpose()*(P-1)                         # orientation of the first half-plane in our convention for the 56
ID = mat([[int(i == j) for j in range(56)] for i in range(56)]); com = lambda a, b: a*b-b*a; H = [com(e, e.transpose()) for e in E]
sl2 = all(com(H[a], E[a]) == E[a]*2 for a in range(3)) and all(com(E[a], x) == ID*0 for a in range(3) for b in range(3) if a != b for x in (E[b], E[b].transpose()))
wt = [[(int(h[i, i])+P//2) % P-P//2 for i in range(56)] for h in H]; say('A0 three commuting sl(2) in the 56, weights at most 3, 1, 2', sl2 and [max(w) for w in wt] == [3, 1, 2])
def diag(d): return flint.nmod_mat(56, 56, [d[i] if i == j else 0 for i in range(56) for j in range(56)], P)
def expo(x, e):
    r = t = ID
    for k in range(1, 5): t = t*e*(x*pow(k, -1, P) % P); r = r+t
    assert t*e == ID*0; return r
def gens(theta, xi):                                  # X_M as 56 matrices, from theta_AB = diag(theta), xi^AB = diag(xi)
    up, dn = [], []
    for a, b in pairs:
        L = [[0]*8 for _ in range(8)]; L[a][b] += theta[b]; L[b][a] -= theta[a]; dn.append(mat(lam(L)))
        L = [[0]*8 for _ in range(8)]; L[a][b] += xi[a]; L[b][a] -= xi[b]; up.append(mat(lam(L)))
    return up+dn
def V56(theta, xi, xy, seven=7):
    U = expo(xy[0][0], E[0])*expo(xy[1][0], E[1])*expo(xy[2][0], E[2]); D = diag([math.prod(pow(xy[a][1], wt[a][i], P) for a in range(3)) % P for i in range(56)])
    M = U*D*U.transpose(); Mi = M.inv(); X = gens(theta, xi); ent = (Mi*flint.nmod_mat(56, 3136, [int(v) for m in X for v in m.entries()], P)).entries(); s = 0
    for k, m in enumerate(X):
        xa = flint.nmod_mat(56, 56, ent[3136*k:3136*(k+1)], P); s += sum(int(a)*int(b) for a, b in zip(m.entries(), (Mi*xa*M).entries())); q = m*xa; s += seven*sum(int(q[i, i]) for i in range(56))
    return s*pow(672, -1, P) % P
# ---------------------------------------------------------------- the printed superpotential, with p = q of Table I
# The fourth line is not in Table I: SO(4,4) with the other choice of the Z2, for which the two singlets change places.
TABLE = {'SO(8)': (2, 2, 2, 2), 'SO(6,2)': (-2, 2, 2, -2), 'SO(4,4)': (2, 2, -2, -2), "SO(4,4)'": (-2, 2, -2, 2)}
SIGNS = {'SO(8)': [1]*8, 'SO(6,2)': [-1, 1, 1, 1, 1, 1, 1, -1], 'SO(4,4)': None, "SO(4,4)'": None}                             # theta_AB; the last two are found below
def VN1(p, c, F1, F2, F3, three=3):                   # F_I = (Phi, conj Phi), n = (3,1,3); V = e^K (K^-1 |D W|^2 - 3 |W|^2)
    def W(k):
        a, b, d = F1[k], F2[k], F3[k]; aa, dd, ab, ad = a*a, d*d, a*b, a*d; ad3 = ad*ad*ad; bd = b*d
        w = p[0]*(aa*a)+3*p[1]*(a*dd)+3*p[2]*(ab*d)+p[3]*(b*ad3)+c*(p[0]*(b*(dd*d))+3*p[1]*(aa*bd)+3*p[2]*(aa*dd)+p[3])
        g1 = 3*p[0]*aa+3*p[1]*dd+3*p[2]*bd+3*p[3]*(aa*(bd*dd))+c*(6*p[1]*(a*bd)+6*p[2]*(a*dd))
        g2 = 3*p[2]*ad+p[3]*ad3+c*(p[0]*(dd*d)+3*p[1]*(aa*d)); g3 = 6*p[1]*ad+3*p[2]*ab+3*p[3]*(aa*a*b*dd)+c*(3*p[0]*(b*dd)+3*p[1]*(aa*b)+6*p[2]*(aa*d))
        return w, (g1, g2, g3)
    (w, g), (wb, gb) = W(0), W(1); s = -three*(w*wb); eK = None
    for n, f, x, y in ((3, F1, g[0], gb[0]), (1, F2, g[1], gb[1]), (3, F3, g[2], gb[2])):
        d = f[0]-f[1]; q = d.inv(); L = -(d*d)*INV[n]; s = s+(x-n*w*q)*(y+n*wb*q)*L; im2 = (d*MI).inv()         # -i (Phi - conj Phi) = 2 Im Phi
        e = im2 if n == 1 else im2*im2*im2; eK = e if eK is None else eK*e
    return s*eK
def setup(kind):                                      # constants of the number type
    global INV, MI, w_, wb_, HALF
    if kind is F: INV = {n: F(n).inv() for n in (1, 2, 3, 6, 24, 576)}; MI = F(-IM); w_, wb_ = F(W3), F(W3*W3)
    else: INV = {n: B(0, 0, 0., lg(n)) for n in (1, 2, 3, 6, 24, 576)}; MI = w_ = wb_ = B()
    HALF = INV[2]
setup(F); R = lambda: F(rnd.randrange(1, P)); I_ = F(IM)
def pt(x, y): return (x+I_*y, x-I_*y) if isinstance(x, F) else (x+y, x+y)
def partA(npt=3):
    worst = 0
    for name, p in TABLE.items():
        for th in ([SIGNS[name]] if SIGNS[name] else [[s1, s2, s3, s2, s3, s2, s3, s8] for s1, s2, s3, s8 in ((1, -1, 1, -1), (-1, -1, 1, 1), (1, 1, -1, -1), (-1, 1, -1, 1))]):
            ok = []
            for _ in range(npt):
                xy = [(R(), R()) for _ in range(3)]; c = R(); xi = [(c*t).v for t in th]; ok.append(V56(th, xi, [(x.v, y.v) for x, y in xy]) == VN1(p, c, *[pt(x, y) for x, y in xy]).v)
            if all(ok) or SIGNS[name]: break
        say('A1 %s, all c: V(56) = V(N=1), %d random points' % (name, npt), all(ok), 'theta = diag%s' % (tuple(th),)); SIGNS[name] = th
    # degree: M and its inverse are polynomials of degree 12 divided by y1^3 y2 y3^2; X has degree 1 in c. So y1^9 y2^3 y3^6 V(56) has degree <= 38, and the N = 1 side <= 16+11.
    big = [abs(int(x)) for x in (3, 1, 2)]; print('    degree of the difference times y1^9 y2^3 y3^6: at most 38 in (c, x_I, y_I); probability of an accident at one point <= 38/p = %.1e' % (38/P))
    th = SIGNS['SO(6,2)']; xy = [(R(), R()) for _ in range(3)]; c = R(); a = VN1(TABLE['SO(6,2)'], c, *[pt(x, y) for x, y in xy]).v; q = [(x.v, y.v) for x, y in xy]; xi = [(c*t).v for t in th]
    say('A2 control: 7 replaced by 8, sign of xi, one sign of theta', a == V56(th, xi, q) and a != V56(th, xi, q, 8) and a != V56(th, [-x % P for x in xi], q) and a != V56([1]*8, [c.v]*8, q), 'three wrong formulas rejected')
# ---------------------------------------------------------------- part B: three labels
CASE = {'SO(8)': (1, 1, (0, 1, 2)), 'SO(6,2)': (1, 1, (0, 2, 1)), 'SO(4,4)': (-1, -1, (0, 1, 2)), "SO(4,4)'": (-1, -1, (0, 2, 1))}                # e, sign of c, order of the weights
def cj(z): return (z[1], z[0])
def mu(*l):
    r = l[0]
    for z in l[1:]: r = (r[0]*z[0], r[1]*z[1])
    return r
def ad(a, b, k=1): return (a[0]+k*b[0], a[1]+k*b[1])
def re(z): return (z[0]+z[1])*HALF
def three_label(A, b, sig, chi, e, spoil=None):       # the formulas of the paper; Im t is absorbed: A, b, sig are divided by the right powers before
    s = lambda k, v: v+1 if spoil == k else v
    ab = [z[0]*z[1] for z in A]; bb = [z[0]*z[1] for z in b]; p0 = (ab[0]+ab[1]+ab[2])*INV[6]; Sb = (bb[0]+bb[1]+bb[2])*INV[3]
    v = [re(mu(ad(z, sig), cj(sig))) for z in b]; n = [Sb-z*HALF for z in bb]; Z = [s('4n', 4)*x+s('2v', 2)*y for x, y in zip(n, v)]; H = [s('2p', 2)*p0-s('6v', 6)*y for y in v]
    l = [H[a]-chi[(a+1) % 3]*Z[(a+2) % 3]-chi[(a+2) % 3]*Z[(a+1) % 3] for a in range(3)]; D = chi[0]*l[0]*l[0]+chi[1]*l[1]*l[1]+chi[2]*l[2]*l[2]; h = chi[0]*H[0]+chi[1]*H[1]+chi[2]*H[2]
    return dict(p0=p0, v=v, n=n, D=D, h=h, Z0=e*(h-s('4p', 4)*p0))
def point(kind, name, rot=False, spoil=None):
    """all quantities at one random point (c, t, u, v); returns the list of pairs that must be equal"""
    X = R if kind is F else (lambda: B(1)); one = F(1) if kind is F else B(); p = TABLE[name]; e, sc, order = CASE[name]; c, tx, ty, ux, uy, vx, vy = [X() for _ in range(7)]
    t = pt(tx, ty); vv = pt(vx, vy); yi = ty.inv(); k = sc*c; out = []
    # the weights w_a as cubic forms (a, b, c, d)/2 of the paper, polarised: (a xyz + b (xy+yz+zx) + c (x+y+z) + d)/2 at y = 1
    w = [[(0, 2*k, 2, 0), (3, -k, -1, 3*k), (-3, -k, -1, -3*k)][j] for j in order]
    def forms(t):                                     # A_a, b_a, sig without the powers of sqrt(Im t)
        T, Tb = t; A = [(pol3(q, T, T, T), pol3(q, Tb, Tb, Tb)) for q in w]; b = [(pol3(q, T, T, Tb), pol3(q, Tb, Tb, T)) for q in w]
        return A, b, ((k*T-1)*I_K, (k*Tb-1)*(-1)*I_K)
    def pol3(q, x, y, z): return (q[0]*(x*y*z)+q[1]*(x*y+y*z+z*x)+q[2]*(x+y+z)+q[3])*HALF
    I_K = I_ if kind is F else B(); q = vv[0]*vv[1]; iy = vy.inv(); chi = [-(vx*iy)*(vx*iy), -((q-1)*HALF*iy)*((q-1)*HALF*iy), ((q+1)*HALF*iy)*((q+1)*HALF*iy)]
    A, b, sg = forms(t); y3 = yi*yi*yi
    # N = 8 conditions, cleared of sqrt(Im t): |A|^2/y^3 = |b/y - 2 sig|^2/y, A conj(b/y+sig) = y (b/y+sig)(b/y-2sig)
    by = [(z[0]*yi, z[1]*yi) for z in b]; Ay = [(z[0]*yi, z[1]*yi) for z in A]
    for a in range(3): g = ad(by[a], sg); d = ad(by[a], sg, -2); out += [('N=8', Ay[a][0]*Ay[a][1], d[0]*d[1]), ('N=8', Ay[a][0]*g[1], g[0]*d[0])]
    # u: V is linear in U = ((1+|u|^2)/2, Re u, (|u|^2-1)/2)/Im u
    def ZX(tt, vv):
        V = lambda x, y: VN1(p, c, tt, pt_const(kind, x, y), vv); V1, V2, V3, V4 = V(0, 1), V(1, 1), V(-1, 1), V(0, 2); S = (V2+V3)*HALF-V1; T = V4-V1; X2 = 2*T-S; X0 = 3*S-2*T; return V1-X0, (X0, (V2-V3)*HALF, X2)
    Z0, X_ = ZX(t, vv); uu = pt(ux, uy); q = uu[0]*uu[1]; iu = uy.inv(); U = ((1+q)*HALF*iu, ux*iu, (q-1)*HALF*iu)
    out.append(('V linear in U', VN1(p, c, t, uu, vv), Z0+X_[0]*U[0]+X_[1]*U[1]+X_[2]*U[2])); D = X_[0]*X_[0]-X_[1]*X_[1]-X_[2]*X_[2]
    # units |sig| = 1, sig = 1:  b' = b/(y sig), A' = A conj(sig)/(y sig^2)
    si = (sg[0].inv(), sg[1].inv()); b1 = [mu(z, si) for z in by]; A1 = [mu(z, cj(sg), si, si) for z in Ay]; one2 = (one, one); m2 = sg[0]*sg[1]*yi                    # m2 = |sig|^2
    r = three_label(A1, b1, one2, chi, e, spoil); f = INV[6]*m2; out += [('Z', Z0, f*r['Z0']), ('D', D, f*f*r['D'])]
    # th, xi, zeta
    mm = [(one, one), (w_, wb_), (wb_, w_)]; th = (0*one, 0*one); xi = th; ze = th
    for a in range(3): x = re(b1[a]); iyy = (b1[a][0]-b1[a][1])*HALF; th = ad(th, (mm[a][0]*x, mm[a][1]*x)); xi = ad(xi, (mm[a][0]*iyy, -1*(mm[a][1]*iyy))); ze = ad(ze, (mm[a][1]*chi[a], mm[a][0]*chi[a]))
    th = (th[0]*INV[3], th[1]*INV[3]); xi = (xi[0]*INV[3], xi[1]*INV[3]); a2, x2 = th[0]*th[1], xi[0]*xi[1]; N = a2+x2; j = re(mu(th, cj(xi))); j2 = j*j; Q = a2+j2; gg = ad(mu(xi, xi), mu(th, th), -1)
    out.append(('N=8 equation', 8*j2+3*a2-x2+2*re(mu(th, gg)), one)); out.append(('p0', r['p0'], N+2))
    for a in range(3):
        cm = cj(mm[a]); out += [('v', r['v'][a], 1+2*re(mu(cm, th))), ('n', r['n'][a], N+re(mu(mm[a], gg))), ('chi', 3*chi[a], 1+2*re(mu(mm[a], ze)))]
    rho = (N-1)*(N-1)-36*Q; qq = 16*j2+4*a2-1; gc = cj(gg); m_ = ad(ad(ad(mu(gc, gc), mu(th, gc), -4), mu(th, th), -32), ad((6*gg[0], 6*gg[1]), (N*th[1], N*th[0]), -12))
    z2 = mu(ze, ze); f0 = qq*(re(mu(z2, ze))-1)+rho*(ze[0]*ze[1]-1)+re(mu(m_, ad(z2, cj(ze), -1))); hh = 2*(N-1)-12*re(mu(th, ze)); out += [('h', r['h'], hh), ('D = h^2+(8/3)F', 3*(r['D']-r['h']*r['h']), 8*f0)]
    # derivative in t: dt = -2 i Im(t) eps sig/conj(sig), eps = (th+xi) conj(th-xi)-1; flow dA = 3 eps b, db = 2 eps conj(b)+conj(eps) A, dsig = -eps conj(sig)
    ep = ad(mu(ad(th, xi), cj(ad(th, xi, -1))), one2, -1); dt = mu((t[1]-t[0], t[0]-t[1]), ep, sg, cj(si)); jt = (J(t[0], dt[0]), J(t[1], dt[1])); ze0 = 0*one
    jv = [(J(z[0], ze0), J(z[1], ze0)) for z in (vv,)][0]; Zj, Xj = ZX(jt, jv); Dj = Xj[0]*Xj[0]-Xj[1]*Xj[1]-Xj[2]*Xj[2]
    fA = [(J(A1[a][0], 3*(ep[0]*b1[a][0])), J(A1[a][1], 3*(ep[1]*b1[a][1]))) for a in range(3)]; fb = [(J(b1[a][0], 2*(ep[0]*b1[a][1])+ep[1]*A1[a][0]), J(b1[a][1], 2*(ep[1]*b1[a][0])+ep[0]*A1[a][1])) for a in range(3)]
    fs = (J(one, -ep[0]), J(one, -ep[1])); rj = three_label(fA, fb, fs, [J(x, ze0) for x in chi], e, spoil); out += [('dZ/dt', Zj.y, f*rj['Z0'].y), ('dD/dt', Dj.y, f*f*rj['D'].y), ('dp0', rj['p0'].y, 6*(ep[0]*ep[1])), ('|eps|^2', ep[0]*ep[1], (N+1)*(N+1)-4*Q)]
    for a in range(3): v, n = r['v'][a], r['n'][a]; out += [('dv', rj['v'][a].y, 2*(v*(N+2-v))), ('dn', rj['n'][a].y, 6*((N+1)*n)+2*(N*v)+4*((v-1)*(v-1))+2-24*Q)]
    return out
def pt_const(kind, x, y): return (F(x)+I_*y, F(x)-I_*y) if kind is F else (B(0, 0, 2.), B(0, 0, 2.))
def partB(npt=4):
    setup(B); dg = ht = 0; acc = {}
    for name in TABLE:
        for nm, a, b in point(B, name): q = a+b; acc[nm] = max(acc.get(nm, (0, 0)), (q.n, q.a)); dg = max(dg, q.n); ht = max(ht, q.a)
    setup(F); print('    bounds from the same formulas: degree <= %d, height <= %.0f bits; probability of an accident <= %.0e (degree) + %.0e (prime)' % (dg, ht, dg/(P-1), 4*ht/60/NPR))
    for name in TABLE:
        res = {}
        for _ in range(npt):
            for nm, a, b in point(F, name): res.setdefault(nm, []).append((a-b).v == 0)
        say('B %s, all c: %d identities at %d random points' % (name, sum(len(v) for v in res.values())//npt, npt), all(all(v) for v in res.values()), '; '.join(sorted(k for k, v in res.items() if not all(v))))
    hit = []
    for sp in ('4n', '2v', '2p', '6v', '4p'):
        r = point(F, 'SO(8)', spoil=sp); hit.append(any((a-b).v for nm, a, b in r if nm in ('Z', 'D')) and any((a-b).v for nm, a, b in r if nm in ('dZ/dt', 'dD/dt')))
    TABLE['SO(8)'] = (2, 2, 2, 3); hit.append(any((a-b).v for nm, a, b in point(F, 'SO(8)') if nm == 'D')); TABLE['SO(8)'] = (2, 2, 2, 2)
    say('C controls: 4n, 2v, 2p0, 6v, 4p0 changed by one unit; p4 = 3', all(hit), '%d of %d wrong formulas rejected' % (sum(hit), len(hit)))
if __name__ == '__main__':
    print('prime %d (seed %d)' % (P, SEED)); partA(); partB(); print('%s: potential_exact.py, %.0f s' % ('ALL PASSED' if not bad else 'OPEN: '+', '.join(bad), time.time()-T0)); sys.exit(bool(bad))
