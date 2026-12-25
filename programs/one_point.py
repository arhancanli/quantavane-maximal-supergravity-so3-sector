#!/usr/bin/env python3
"""SO(4,4), third row of the table of superpotentials (W), p = (2,2,-2,-2): the steps of the proof of Theorem 1 (Section 2 of the paper), by exact arithmetic. Standard library only.

Theorem 1 is proved by hand; this program is a check. Units: V is divided by 1+c^2.
Part 1. Identities between polynomials with rational coefficients: the potential as P+3Q+U0 X0+U1 X1-U2 X2, the eight blocks, the weights as squares, the vector field, the growth of P+3Q.
Part 2. The polynomials in one variable q at the end of the proof: they are positive because all coefficients are positive after a substitution.
Part 3. Exact rational points: the potential and its derivative are computed from the superpotential alone and compared with this form, with the inequality of Theorem 1 (b) and with the bound D <= 4AB.
The sign of X_2 (here minus the one of the paper), the letters A, B, S, s for C_+, C_-, S_+, S_-, and al = (g1,-g2) are choices of this program.
Controls: every identity is tried with one changed constant and must fail; the inequality with 2.01 in place of 2, and the same inequality for the other three rows, must fail.
usage: one_point.py [SEED].  Prints lines RESULT ... PASSED or OPEN; exit code 1 if anything is open."""
import random, sys, time
from fractions import Fraction as Fr
T0 = time.time(); bad = []; SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 20261226; rnd = random.Random(SEED)
def res(name, ok, text=''): print('RESULT %-86s %s %s' % (name, 'PASSED' if ok else 'OPEN', text), flush=True); ok or bad.append(name)
class Po:                                             # polynomial: dictionary (exponents) -> rational coefficient
    n = 0
    __slots__ = ('d',)
    def __init__(s, d=None): s.d = {k: v for k, v in (d or {}).items() if v}
    @staticmethod
    def c(x): return x if isinstance(x, Po) else Po({(0,)*Po.n: Fr(x)})
    def __add__(s, o):
        r = dict(s.d)
        for k, v in Po.c(o).d.items(): r[k] = r.get(k, 0)+v
        return Po(r)
    __radd__ = __add__
    def __neg__(s): return Po({k: -v for k, v in s.d.items()})
    def __sub__(s, o): return s+(-Po.c(o))
    def __rsub__(s, o): return Po.c(o)-s
    def __mul__(s, o):
        o = Po.c(o); r = {}
        for a, x in s.d.items():
            for b, y in o.d.items(): k = tuple(i+j for i, j in zip(a, b)); r[k] = r.get(k, 0)+x*y
        return Po(r)
    __rmul__ = __mul__
    def __pow__(s, m):
        r = Po.c(1)
        for _ in range(m): r = r*s
        return r
    def zero(s): return not s.d
def gens(m): Po.n = m; return [Po({tuple(int(i == j) for i in range(m)): Fr(1)}) for j in range(m)]
def reduce(p, rules):                                 # rules: {index i: polynomial that replaces (variable i)^2}
    for i, q in rules.items():
        while any(k[i] > 1 for k in p.d):
            r = Po()
            for k, v in p.d.items(): r = r+(Po({k: v}) if k[i] < 2 else Po({k[:i]+(k[i]-2,)+k[i+1:]: v})*q)
            p = r
    return p
def test(name, f):                                    # f(k) = list of differences of two sides; k = 0: the identity, k = 1: one constant changed
    good, ctl = all(q.zero() for q in f(0)), any(not q.zero() for q in f(1)); res(name, good and ctl, ' control rejected: %s' % ctl)
# ---------------------------------------------------------------- the functions of the paper, for numbers and for polynomials
def kap_X(g1, g2, T, x, k=0):                         # T = (T1,T2,T), x = (x1,x2,x); returns kappa, X0, X1, X2 with V/(1+c^2) = kappa+U0 X0+U1 X1-U2 X2
    T1, T2, T3 = T; x1, x2, x3 = x; P = T3**3+g2*T2**3-g1*T1**3; Q = T3*x3**2-g1*T1*x1**2+g2*T2*x2**2
    X0 = x3*(x3**2*P+3*T3**2*(g2*T2*x2**2-g1*T1*x1**2)+3*T3*(T1**2*x1**2+T2**2*x2**2-(1+k)))
    X1 = x1*(-x1**2*P-3*T1**2*(T3*x3**2+g2*T2*x2**2)+3*g1*T1*(T2**2*x2**2+T3**2*x3**2-1))
    X2 = -x2*(x2**2*P+3*T2**2*(T3*x3**2-g1*T1*x1**2)+3*g2*T2*(T1**2*x1**2+T3**2*x3**2-1))
    return P+3*Q, X0, X1, X2
def weights(n, k, al, nu):                            # the numbers 8 P_i, 8 M_i, i = 1, 2, 3, 4
    c1, c2 = al[0]*n[0]**3+al[1]*n[1]**3, nu[0]*k[0]**3+nu[1]*k[1]**3; g, h1 = al[0]*n[0]*k[0]**2+al[1]*n[1]*k[1]**2, nu[0]*k[0]*n[0]**2+nu[1]*k[1]*n[1]**2
    i, j = n[0]**2*k[0]**2+n[1]**2*k[1]**2, al[0]*nu[0]*n[0]*k[0]+al[1]*nu[1]*n[1]*k[1]; s3 = c1*c2+3*g*h1+3*i*j-6*(al[0]*nu[0]*n[0]**3*k[0]**3+al[1]*nu[1]*n[1]**3*k[1]**3)
    P = [1+3*i+3*j+s3, 3*(1-i+j-s3), 3*(1-i-j+s3), 1+3*i-3*j-s3]; M = [-(c1+c2+3*g+3*h1), -3*(c1-c2-g+h1), -3*(c1+c2-g-h1), -(c1-c2+3*g-3*h1)]
    return P, M, (c1, c2, g, h1, i, j, s3)
def blocks(A, B, S, s, k=0):                          # W_i^+ and W_i^-, i = 1, 2, 3, 4
    return [[A**3+e*S**3-3*A, A*A*B+e*S*S*s-(2+k)*A-B, A*B*B+e*S*s*s-A-2*B, B**3+e*s**3-3*B] for e in (1, -1)]
# ---------------------------------------------------------------- part 1
def potential(k):                                     # both sides times (2 Im t)^3 2 Im u (2 Im v)^3 (1+c^2): polynomials in c and the six real fields
    c, a, b, x, y, m, q = gens(7); cm = lambda z, w: (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]); one = (Po.c(1), Po.c(0)); pw = [[one] for _ in range(3)]
    for l, z in zip(pw, ((a, b), (x, y), (m, q))):
        for _ in range(3): l.append(cm(l[-1], z))
    mon = [(2, 0, 3, 0, 0), (6, 0, 1, 0, 2), (-6, 0, 1, 1, 1), (-2, 0, 3, 1, 3), (2, 1, 0, 1, 3), (6, 1, 2, 1, 1), (-6, 1, 2, 0, 2), (-2, 1, 0, 0, 0)]
    def lin(l): return sum((v[0] for v in l), Po()), sum((v[1] for v in l), Po())
    def mo(f, ce, E): z = cm(cm(pw[0][E[0]], pw[1][E[1]]), pw[2][E[2]]); r = f*c if ce else Po.c(f); return r*z[0], r*z[1]
    W = lin([mo(f, ce, E) for f, ce, *E in mon]); n = (3, 1, 3); Y = (b, y, q); V = -3*(W[0]*W[0]+W[1]*W[1])
    for i in range(3):                                # (Phi - conj Phi) D W = 2 i Y dW - n W
        d = lin([mo(f*E[i], ce, [E[j]-(j == i) for j in range(3)]) for f, ce, *E in mon if E[i]]); z = (-2*Y[i]*d[1]-n[i]*W[0], 2*Y[i]*d[0]-n[i]*W[1]); V = V+(z[0]*z[0]+z[1]*z[1])*Fr(1, n[i])
    hy = lambda z: (2*z[0], z[0]**2+z[1]**2-1, z[0]**2+z[1]**2+1); T, U, X = hy((a, b)), hy((x, y)), hy((m, q)); g1, g2, M, t2, v2 = 2*c, 1-c*c, 1+c*c, 4*b*b, 4*q*q       # each coordinate times 2 Im
    (T1, T2, T3), (x1, x2, x3) = T, X; P = M*T3**3+g2*T2**3-g1*T1**3; Q = M*T3*x3**2-g1*T1*x1**2+g2*T2*x2**2
    X0 = x3*(x3**2*P+3*T3**2*(g2*T2*x2**2-g1*T1*x1**2)+3*M*T3*(T1**2*x1**2+T2**2*x2**2-(1+k)*t2*v2))
    X1 = x1*(-x1**2*P-3*T1**2*(M*T3*x3**2+g2*T2*x2**2)+3*g1*T1*(T2**2*x2**2+T3**2*x3**2-t2*v2)); Y2 = x2*(x2**2*P+3*T2**2*(M*T3*x3**2-g1*T1*x1**2)+3*g2*T2*(T1**2*x1**2+T3**2*x3**2-t2*v2))
    return [V-((P*v2+3*Q*t2)*2*q*2*y+U[2]*X0+U[0]*X1+U[1]*Y2)]
test('potential: V/(1+c^2) = P+3Q+U0 X0+U1 X1-U2 X2, all c and all six fields', potential)
def mixture(k):
    T, R, x, y, n1, n2, k1, k2, a1, a2, v1, v2 = gens(12); _, X0, X1, X2 = kap_X(a1, -a2, (R*n1, R*n2, T), (y*k1, y*k2, x)); P, M, (c1, c2, g, h1, i, j, s3) = weights((n1, n2), (k1, k2), (a1, a2), (v1, v2))
    X, Y, U, Z = T*x, R*y, R*x, T*y; cub = X**3+3*j*X*X*Y+3*i*X*Y*Y+s3*Y**3-3*X-3*j*Y-c1*U**3-3*g*U*Z*Z-3*h1*U*U*Z-c2*Z**3
    return [X0+v1*X1+v2*X2-cub-k*Y]
test('X0+nu1 X1+nu2 X2 as a cubic form in Tx, Ry, Rx, Ty', mixture)           # no relation between the variables is used
def eight(k):
    A, B, S, s, i, j, s3, c1, c2, g, h1 = gens(11); P = [1+3*i+3*j+s3, 3*(1-i+j-s3), 3*(1-i-j+s3), 1+3*i-3*j-s3]; M = [-(c1+c2+3*g+3*h1), -3*(c1-c2-g+h1), -3*(c1+c2-g-h1), -(c1-c2+3*g-3*h1)]; h = Fr(1, 2)
    X, Y, U, Z = (A+B)*h, (A-B)*h, (S+s)*h, (S-s)*h; cub = X**3+3*j*X*X*Y+3*i*X*Y*Y+s3*Y**3-3*X-3*j*Y-c1*U**3-3*g*U*Z*Z-3*h1*U*U*Z-c2*Z**3; W = blocks(A, B, S, s, k)
    return [16*cub-sum(((P[l]+M[l])*W[0][l]+(P[l]-M[l])*W[1][l] for l in range(4)), Po()), sum(P, Po())-8]
test('the cubic form is the mean of the eight blocks; the P_i have sum 1', eight)
def squares(k):                                       # half angles; the weight (P_i+M_i)/2 is a square, and the other ones by n -> -n, k -> -k
    a0, a1, b0, b1, f, F, h, H = gens(8); rules = {1: 1-a0*a0, 3: 1-b0*b0, 5: 1-f*f, 7: 1-h*h}; out = []
    un = lambda p, q: (p*p-q*q, 2*p*q); al, nu = un(a0, a1), un(b0, b1)
    def sq(f, F, h, H):                               # f, F = cos, sin of phi/2; h, H = cos, sin of chi/2
        X, Y, X_, Y_ = F*H, f*h, f*H, F*h
        l1 = a0*b0*X*(X*X+3*Y*Y)-a1*b0*X_*(X_*X_+3*Y_*Y_)-a0*b1*Y_*(Y_*Y_+3*X_*X_)+a1*b1*Y*(Y*Y+(3+k)*X*X)
        l2 = a0*b0*Y_*(X*X+Y*Y-2*X_*X_)-a1*b0*Y*(X_*X_+Y_*Y_-2*X*X)+a0*b1*X*(X_*X_+Y_*Y_-2*Y*Y)-a1*b1*X_*(X*X+Y*Y-2*Y_*Y_)
        return l1*l1, 3*l2*l2
    P, M, _ = weights(un(f, F), un(h, H), al, nu); t, v = (-F, f), (-H, h)      # (cos, sin) of phi/2+pi/2: n -> -n
    for l, m, (p, q) in ((0, 1, ((f, F), (h, H))), (0, -1, (t, v)), (3, 1, ((f, F), v)), (3, -1, (t, (h, H)))):
        s1, s2 = sq(*p, *q); r = 1 if l == 0 else 2; out += [P[l]+m*M[l]-16*s1, P[r]+m*M[r]-16*s2]
    return [reduce(p, rules) for p in out]
test('all eight weights are squares of linear forms in (b0,b1)', squares)
def field(k):                                         # the derivative along the field; T^2 = 1+R^2, x^2 = 1+y^2, then S^2 = A^2-1, s^2 = B^2-1
    T, R, x, y = gens(4); ru = {0: 1+R*R, 2: 1+y*y}; d = lambda p, D: sum((Po({tuple(e-(i == j) for i, e in enumerate(m)): v*m[j]})*D[j] for m, v in p.d.items() for j in range(len(D)) if m[j]), Po())
    D = [R*R*T, T*T*R, y*y*x, x*x*y]; A, B, S, s = T*x+R*y, T*x-R*y, R*x+T*y, R*x-T*y; out = [reduce(p, ru) for p in (d(A, D)-S*S*B, d(B, D)-s*s*A, d(S, D)-A*B*S, d(s, D)-A*B*s, S*S-A*A+1, s*s-B*B+1)]
    A, B, S, s = gens(4); ru = {2: A*A-1, 3: B*B-1}; D = [S*S*B, s*s*A, A*B*S, A*B*s]; W = blocks(A, B, S, s)
    for l, e in ((0, 1), (1, -1)):
        Y = [d(w, D)-A*B*w for w in W[l]]
        out += [reduce(p, ru) for p in (Y[0]-B*(2*A**4+2*e*A*S**3-3*A*A+3+k), Y[1]-(2*B+A-A**3+2*A*B*S*S*(B+e*s)), Y[2]-(2*A+B-B**3+2*A*B*s*s*(A+e*S)), Y[3]-A*(2*B**4+2*e*B*s**3-3*B*B+3))]
        out += [reduce(p, ru) for p in (W[l][0]-(-2*A+S*S*(A+e*S)), W[l][1]-(-2*B+(B+e*s)*(A-B+e*s)**2), W[l][2]-(-2*B+s*s*(A+e*S)), W[l][3]-(-2*B+s*s*(B+e*s)))]
    return out
test('the field on A, B, S, s; delta W - AB W for the eight blocks; the second form of the blocks', field)
def grow(k):                                          # delta (P+3Q) at c1 = g = 1, multiplied by E = T+R = 1/(T-R)
    T, R, y = gens(3); ru = {0: 1+R*R}; G = R*T; f = 3*T*T*R*R*(T-R)+3*(R*R*T*(1+y*y)+2*T*(1+y*y)*y*y-T*T*R*y*y-2*R*(1+y*y)*y*y)
    return [reduce(f*(T+R)-3*(2*G*G+G*R*R+(2+k-G)*y*y+2*y**4), ru)]
test('growth of P+3Q: delta(P+3Q) at c1 = g = 1', grow)
# ---------------------------------------------------------------- part 2: polynomials in q = E^2 = e^(2 r_t); m = T^2+y^2, l = (2q+1)/(3E)
def ends(k):
    q, z = gens(2); G4, T4, R4 = q*q-1, (q+1)**2, (q-1)**2          # 4q G, 4q T^2, 4q R^2;  G = RT
    d = 2*q+1; a2 = 6*d-3*q                                         # d E a2, from 6-3q/(2q+1)
    a1 = 12*q*d*6-9*G4*d-18*q*T4-4*q*d*d                            # 12 q d E a1, from 3(2-G)-2T^2 3q/d-d/3
    a0 = (q+1)*d*(18*G4**2+9*G4*R4)+192*q**3*d-9*q*(q+1)*T4**2-4*q*(q+1)*T4*d*d      # 48 q^2 (q+1) d E a0 with 2B >= 2 and E >= 2q/(q+1)
    p1, p0 = -52*q**3+83*q*q+68*q+9, (q-1)**2*(29*q**4-(6+k)*q**3+54*q*q+50*q+9); p7 = 428*q**7+1104*q**6+14467*q**5-10241*q**4-25074*q**3-6550*q*q+1971*q+567
    return [a2-(9*q+6), a1-p1, a0-p0, 12*p0*(9*q+6)-(q+1)*p1**2-p7]
test('coefficients a2, a1, a0 of y^4, y^2, 1 and 4 a0 a2 - a1^2', ends)
def shifted(co, num, den):                            # coefficients (highest first) of the polynomial at q = num/den, times den^degree; num, den = (constant, linear)
    n = len(co)-1; mul = lambda p, r: [sum(p[i]*r[j-i] for i in range(len(p)) if 0 <= j-i < len(r)) for j in range(len(p)+len(r)-1)]; tot = [0]*(n+1)
    for i, c in enumerate(co):
        p = [c]
        for _ in range(n-i): p = mul(p, num)
        for _ in range(i): p = mul(p, den)
        tot = [u+v for u, v in zip(tot, p)]
    return tot
pos = lambda co, num, den: min(shifted(co, num, den)) > 0
res('29q^4-6q^3+54q^2+50q+9 > 0 for q >= 1', pos([29, -6, 54, 50, 9], (1, 1), (1, 0)))
res('a1 > 0 for 1 <= q <= 2', pos([-52, 83, 68, 9], (1, 2), (1, 1)), ' control, 1 <= q <= 3 rejected: %s' % (not pos([-52, 83, 68, 9], (1, 3), (1, 1)))); pos([-52, 83, 68, 9], (1, 3), (1, 1)) and bad.append('control a1')
P7 = [428, 1104, 14467, -10241, -25074, -6550, 1971, 567]
res('4 a0 a2 - a1^2 > 0 for q >= 2', pos(P7, (2, 1), (1, 0)), ' control, q >= 1 rejected: %s' % (not pos(P7, (1, 1), (1, 0)))); pos(P7, (1, 1), (1, 0)) and bad.append('control P7')
# ---------------------------------------------------------------- part 3: rational points, V only from the superpotential
class Du:                                             # a + b epsilon, epsilon^2 = 0
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a, s.b = a, b
    @staticmethod
    def c(x): return x if isinstance(x, Du) else Du(x)
    def __add__(s, o): o = Du.c(o); return Du(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return Du(-s.a, -s.b)
    def __sub__(s, o): return s+(-Du.c(o))
    def __rsub__(s, o): return Du.c(o)-s
    def __mul__(s, o): o = Du.c(o); return Du(s.a*o.a, s.a*o.b+s.b*o.a)
    __rmul__ = __mul__
    def inv(s): a = Fr(s.a); return Du(1/a, -s.b/a**2)
ROWS = {'SO(8)': (2, 2, 2, 2), 'SO(6,2)': (-2, 2, 2, -2), 'SO(4,4)': (2, 2, -2, -2), "SO(4,4)'": (-2, 2, -2, 2)}
def Vsup(row, c, t, u, v):                            # t = (Re, Im), numbers or dual numbers; V of (V), (W), divided by 1+c^2
    p1, p2, p3, p4 = ROWS[row]; Z = [t, u, v]; n = (3, 1, 3); mon = [(p1, (3, 0, 0)), (3*p2, (1, 0, 2)), (3*p3, (1, 1, 1)), (p4, (3, 1, 3)), (c*p1, (0, 1, 3)), (3*c*p2, (2, 1, 1)), (3*c*p3, (2, 0, 2)), (c*p4, (0, 0, 0))]
    cm = lambda z, w: (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])
    def ev(l):
        r, i = Du(0), Du(0)
        for f, E in l:
            z = (Du(1), Du(0))
            for k in range(3):
                for _ in range(E[k]): z = cm(z, Z[k])
            r, i = r+f*z[0], i+f*z[1]
        return r, i
    W = ev(mon); V = -3*(W[0]*W[0]+W[1]*W[1]); K = Du(1)
    for k in range(3):
        d = ev([(f*E[k], tuple(E[j]-(j == k) for j in range(3))) for f, E in mon if E[k]]); Y = Z[k][1]; z = (-2*Y*d[1]-n[k]*W[0], 2*Y*d[0]-n[k]*W[1]); V = V+Fr(1, n[k])*(z[0]*z[0]+z[1]*z[1])
        for _ in range(n[k]): K = K*(2*Y)
    return V*K.inv()*Fr(1, 1+c*c)
def unit():
    p = Fr(rnd.randint(-30, 30), rnd.randint(1, 30)); s = rnd.choice((1, -1)); return s*(1-p*p)/(1+p*p), 2*p/(1+p*p)
def ch(big): e = Fr(rnd.randint(100, 100+big), 100); return (e+1/e)/2, (e-1/e)/2
def place(z):                                         # hyperboloid -> half-plane: Im z = 1/(z3-z2), Re z = z1/(z3-z2), with dual numbers
    y = (z[2]-z[1]).inv(); return z[0]*y, y
def point(row, c, n, k, ct, cv, U):                   # V, delta V, and kappa from V at three places of u
    (T, R), (x, y) = ct, cv; t = [Du(R*n[0], T*T*R*n[0]), Du(R*n[1], T*T*R*n[1]), Du(T, R*R*T)]; v = [Du(y*k[0], x*x*y*k[0]), Du(y*k[1], x*x*y*k[1]), Du(x, y*y*x)]
    f = lambda w: Vsup(row, c, place(t), place([Du(a) for a in w]), place(v)); h = Fr(1, 2); A, B, S, s = T*x+R*y, T*x-R*y, R*x+T*y, R*x-T*y
    p, q = f((Fr(3, 4), 0, Fr(5, 4))), f((-Fr(3, 4), 0, Fr(5, 4))); o = f((0, 0, 1)); X0 = ((p.a+q.a)*h-o.a)*4; kap = o.a-X0; X1 = (p.a-q.a)*Fr(2, 3); w = f((0, Fr(3, 4), Fr(5, 4))); X2 = -(w.a-kap-Fr(5, 4)*X0)*Fr(4, 3)
    return f(U), kap, (X0, X1, X2), A, B
def draw(big):
    n, k, w = unit(), unit(), unit(); m = Fr(rnd.randint(-400, 400), 100); C, H = ch(300); return m, n, k, ch(big), ch(big), (H*w[0], H*w[1], C)
N = 60; ok = [True]*4; timelike = 0
for l in range(N):
    c, n, k, ct, cv, U = draw(120 if l % 2 else 4000); V, kap, X, A, B = point('SO(4,4)', c, n, k, ct, cv, U); T, x = (ct[1]*n[0], ct[1]*n[1], ct[0]), (cv[1]*k[0], cv[1]*k[1], cv[0]); g1, g2 = 2*c/(1+c*c), (1-c*c)/(1+c*c)
    K, *Y = kap_X(g1, g2, T, x); ok[0] &= (K, *Y) == (kap, *X) and V.a == kap+U[2]*X[0]+U[0]*X[1]-U[1]*X[2]; gap = V.b-A*B*(V.a-kap)-2*B*U[2]; ok[1] &= gap >= 0; ok[2] &= kap > 0
    D = X[0]**2-X[1]**2-X[2]**2
    if D > 0 and X[0] < 0: timelike += 1; ok[3] &= D <= 4*A*B
for l in range(400):                                  # more points near t = v = i, where X is past timelike
    c, n, k, *_ = draw(120); ct, cv = ch(60), ch(60); K, *X = kap_X(2*c/(1+c*c), (1-c*c)/(1+c*c), (ct[1]*n[0], ct[1]*n[1], ct[0]), (cv[1]*k[0], cv[1]*k[1], cv[0])); D = X[0]**2-X[1]**2-X[2]**2
    if D > 0 and X[0] < 0: timelike += 1; ok[3] &= D <= 4*(ct[0]*cv[0]+ct[1]*cv[1])*(ct[0]*cv[0]-ct[1]*cv[1])
res('V, kappa, X_0, X_1, X_2 from the superpotential agree with this form, %d points' % N, ok[0])
res('Theorem 1 (b): delta V >= AB (V-kappa)+2B U0, and kappa > 0, %d points' % N, ok[1] and ok[2])
res('D <= 4AB where X_0 < 0 < D, %d points' % timelike, ok[3] and timelike > 20)
I = (Fr(1), Fr(0)); o = point('SO(4,4)', Fr(1, 3), I, I, I, I, (0, 0, Fr(1))); g = lambda f: o[0].b-(o[0].a-o[1])-f
res('t = u = v = i: equality in (b), V/(1+c^2) = 2', g(2) == 0 and o[0].a == 2, ' control, 2.01 in place of 2 rejected: %s' % (g(Fr(201, 100)) < 0)); g(Fr(201, 100)) < 0 or bad.append('control 2.01')
for row in ('SO(8)', 'SO(6,2)', "SO(4,4)'"):          # controls: the inequality is false for the other rows
    no = 0
    for l in range(200): c, n, k, ct, cv, U = draw(400); V, kap, X, A, B = point(row, c, n, k, ct, cv, U); no += V.b < A*B*(V.a-kap)+2*B*U[2]
    res('control: the inequality of Theorem 1 (b) is false for %s' % row, no > 0, ' at %d of 200 points' % no)
print('RESULT all of one_point.py %s, seed %d, %.1f s' % ('OPEN: '+', '.join(bad) if bad else 'PASSED', SEED, time.time()-T0)); sys.exit(1 if bad else 0)
