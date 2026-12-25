#!/usr/bin/env python3
"""Exact identities for the two lines Re v = 0 and |v| = 1 (Section 4 of the paper), by expansion with rational coefficients. Standard library only, no random numbers in part 1 and 2.

Part 1. The closed form of the potential (Proposition 8): V/(1+c^2) = (1/6) [ e (h-12P) + x3 l3 U0 - e x1 l1 U1 - x2 l2 U2 ],
        as an identity between polynomials in c and the six real fields, for SO(8), SO(6,2) and both rows of SO(4,4).
Part 2. The formulas for the labels in T1, T2, T3 and the longer identities that the proof of Theorem 3 uses.
Part 3. The potential in another form (seven variables, one of them conjugated at a time) at random rational points: closed form again, the two reflections,
        and the fact that the second reflection is not a symmetry for SO(7,1) and SO(5,3).
Every identity is also tested with one changed constant (control); the changed one must fail.
Prints lines RESULT ... PASSED or OPEN; exit code 1 if anything is open."""
import random, sys, time
from fractions import Fraction as Fr
T0 = time.time(); bad = []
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
def test(name, f):                                    # f(k) = difference of the two sides; k = 0: the identity, k = 1: one constant changed
    good, ctl = all(q.zero() for q in f(0)), any(not q.zero() for q in f(1)); ok = good and ctl
    print('RESULT %-78s %s  control rejected: %s' % (name, 'PASSED' if ok else 'OPEN', ctl), flush=True); ok or bad.append(name)
TABLE = {'SO(8)': (2, 2, 2, 2, 1), 'SO(6,2)': (-2, 2, 2, -2, 1), 'SO(4,4)': (2, 2, -2, -2, -1), "SO(4,4)'": (-2, 2, -2, 2, -1)}      # p1, p2, p3, p4, e
SWAP = ('SO(6,2)', "SO(4,4)'")                        # labels (1,2,3) = (A,G,B); for the others (A,B,G)
# ---------------------------------------------------------------- part 1: the closed form
cm = lambda a, b: (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def ca(l): return sum((x for x, _ in l), Po.c(0)), sum((y for _, y in l), Po.c(0))
def cp(a, m):
    r = (Po.c(1), Po.c(0))
    for _ in range(m): r = cm(r, a)
    return r
def closed(name):
    p1, p2, p3, p4, e = TABLE[name]; c, a, b, x, y, m, q = gens(7); t, u, v = (a, b), (x, y), (m, q)
    mon = [(p1, 0, (3, 0, 0)), (3*p2, 0, (1, 0, 2)), (3*p3, 0, (1, 1, 1)), (p4, 0, (3, 1, 3)), (p1, 1, (0, 1, 3)), (3*p2, 1, (2, 1, 1)), (3*p3, 1, (2, 0, 2)), (p4, 1, (0, 0, 0))]
    pw = {}
    def P(E):
        if E not in pw: pw[E] = cm(cm(cp(t, E[0]), cp(u, E[1])), cp(v, E[2]))
        return pw[E]
    def term(k, ce, E): z = P(E); f = k*c if ce else Po.c(k); return f*z[0], f*z[1]
    W = ca([term(k, ce, E) for k, ce, E in mon]); n = (3, 1, 3); Y = (b, y, q); tot = -3*(W[0]*W[0]+W[1]*W[1])
    for i in range(3):                                # (Phi - conj Phi) D W = 2 i Y dW - n W
        dW = ca([term(k*E[i], ce, tuple(E[j]-(j == i) for j in range(3))) for k, ce, E in mon if E[i]]); z = (-2*Y[i]*dW[1]-n[i]*W[0], 2*Y[i]*dW[0]-n[i]*W[1]); tot = tot+(z[0]*z[0]+z[1]*z[1])*Fr(1, n[i])
    hy = lambda z: (2*z[0], z[0]**2+z[1]**2-1, z[0]**2+z[1]**2+1); T, U, X = hy(t), hy(u), hy(v); k = c if e == 1 else -c; g1, g2, M = 2*k, 1-c*c, 1+c*c      # tot = V (2 Im t)^3 2 Im u (2 Im v)^3; everything times powers of 2 Im
    Pp = M*T[2]**3+g2*T[1]**3+g1*T[0]**3; g = 4*b*b
    lab = [(-3*g1*T[0]*g, Pp+3*T[1]*T[2]*(M*T[1]+g2*T[2])), (-3*g2*T[1]*g, Pp+3*T[0]*T[2]*(M*T[0]+g1*T[2])), (3*M*T[2]*g, Pp-3*T[0]*T[1]*(g2*T[0]+g1*T[1]))]
    if name in SWAP: lab = [lab[0], lab[2], lab[1]]
    H = [6*(Pp-w[0]) for w in lab]; Z = [6*w[1] for w in lab]; G = 4*q*q; chi = [-X[0]**2, -X[1]**2, X[2]**2]; l = [H[i]*G-chi[(i+1) % 3]*Z[(i+2) % 3]-chi[(i+2) % 3]*Z[(i+1) % 3] for i in range(3)]
    xl = [X[i]*l[i]*U[i] for i in range(3)]; con = (chi[0]*H[0]+chi[1]*H[1]+chi[2]*H[2]-12*Pp*G)*2*q*2*y
    def f(ctl): s0 = -1 if ctl == 1 else 1; r = e*con+s0*xl[2]-e*xl[0]-xl[1]; closed.terms = len(r.d); return [6*tot-r]     # control: the sign of X_0 is changed
    return f
for name in TABLE: f = closed(name); test('closed form of V, %s, all c' % name, f); f(0); print('    %d terms' % closed.terms)
# ---------------------------------------------------------------- part 2: the identities of the proof
Ha, H3, Zb, ch = gens(4); lam = lambda k=0: Ha**2+H3**2+Zb**2-2*Ha*H3-2*Ha*Zb-(2+k)*H3*Zb
la, l3, h = Ha-(1-ch)*Zb, H3-ch*Zb, ch*Ha+(1-ch)*H3
test('D - h^2 = chi (1-chi) Lambda on a line', lambda k: [ch*la**2+(1-ch)*l3**2-h*h-ch*(1-ch)*lam(k)])
test('(H_a - H_3 - Z_b)^2 = Lambda + 4 H_3 Z_b', lambda k: [(Ha-H3-Zb)**2-lam()-(4+k)*H3*Zb])
S, zz, be, _ = gens(4)                                 # Sigma, Z_b or Y, beta;  chi = (1-beta)/2
def types(kind, k):
    De = be*zz; A, B = (S+De)*Fr(1, 2), (S-De)*Fr(1, 2); Z = zz if kind == 1 else 2*S-zz; c_ = (1-be)*Fr(1, 2); la, l3, h = A-(1-c_)*Z, B-c_*Z, c_*A+(1-c_)*B
    es = (S-zz)*Fr(1, 2); eJ = h+es; L = A*A+B*B+Z*Z-2*(A*B+A*Z+B*Z)
    r = [c_*la**2+(1-c_)*l3**2-es*es, L+(2+k)*eJ*zz, eJ*eJ-2*eJ*h-c_*(1-c_)*L, 2*eJ*De+(1-2*c_)*L, eJ-S+(be*be+1)*zz*Fr(1, 2)]
    return r+([la-es, l3-es] if kind == 1 else [l3-(2*be-1)*es])
test('type I:  s^2 = D, Lambda = -2 e J Z_b, l_a = l_3 = e s, (J1), (J2)', lambda k: types(1, k))
test('type II: s^2 = D, Lambda = -2 e J Y, l_3 = (2 beta - 1) e s, (J1), (J2)', lambda k: types(2, k))
kc, x, y = gens(3); m2 = x*x+y*y                      # t = x + i y, kc = c'; the three cubic weights w(t,t,conj t) of (w) in the paper
def cube(w): return w[0]*x*m2+w[1]*(3*x*x+y*y)+w[2]*3*x+w[3], w[0]*y*m2+w[1]*2*x*y+w[2]*y
Wt = [[0*kc, kc, 1+0*kc, 0*kc], [Fr(3, 2)+0*kc, -Fr(1, 2)*kc, -Fr(1, 2)+0*kc, Fr(3, 2)*kc], [-Fr(3, 2)+0*kc, -Fr(1, 2)*kc, -Fr(1, 2)+0*kc, -Fr(3, 2)*kc]]
Bq = [cube(w) for w in Wt]; s2y = (kc*x-1)**2+(kc*y)**2; Tn = [2*x, m2-1, m2+1]; g1, g2, M = 2*kc, 1-kc*kc, 1+kc*kc; ab = [r*r+i*i for r, i in Bq]; tot = ab[0]+ab[1]+ab[2]
P8 = M*Tn[2]**3+g2*Tn[1]**3+g1*Tn[0]**3; vh = [s2y*y+(-kc*y*r+i*(kc*x-1)) for r, i in Bq]
test('|sigma|^2 = (1+c^2)(T3 - g2 T2 - g1 T1)', lambda k: [2*s2y-(M*Tn[2]-g2*Tn[1]-(1+k)*g1*Tn[0])])
test('v_A = -3 g1 T1, v_B = -3 g2 T2, v_G = 3 T3', lambda k: [2*vh[0]+(3+k)*g1*Tn[0]*y, 2*vh[1]+3*g2*Tn[1]*y, 2*vh[2]-3*M*Tn[2]*y])
test('|sigma|^2 (N+2)/(1+c^2) = 3 P', lambda k: [(tot*Fr(1, 6)+2*s2y*y*y)*8-(3+k)*P8])
z = [(4*(tot*Fr(1, 3)-ab[a]*Fr(1, 2))*8+2*8*vh[a]*y)*Fr(1, 6) for a in range(3)]
test('z_A, z_B, z_G', lambda k: [z[0]-P8-(3+k)*Tn[1]*Tn[2]*(M*Tn[1]+g2*Tn[2]), z[1]-P8-3*Tn[0]*Tn[2]*(M*Tn[0]+g1*Tn[2]), z[2]-P8+3*Tn[0]*Tn[1]*(g2*Tn[0]+g1*Tn[1])])
c1, c2, t1, t2, t3 = gens(5); R2 = t1**2+t2**2; P = t3**3+c2*t2**3+c1*t1**3; zA = P+3*t2*t3*(t2+c2*t3); zG = P-3*t1*t2*(c2*t1+c1*t2)
test('2 z_A = (1+g2)(T3+T2)^3 + (1-g2)(T3-T2)^3 + 2 g1 T1^3', lambda k: [2*zA-(1+c2)*(t3+t2)**3-(1-c2)*(t3-t2)**3-(2+k)*c1*t1**3])
test('z_G = T3^3 + Re (g1 + i g2)(T1 + i T2)^3', lambda k: [zG-t3**3-c1*(t1**3-3*t1*t2**2)+(1+k)*c2*(3*t1**2*t2-t2**3)])
test('type II: Y/6 = 3 [T3^3 + (g1 T1 + g2 T2)(R^2 + 2)]', lambda k: [4*P+6*(c1*t1+c2*t2)-zG-3*(t3**3+(c1*t1+c2*t2)*(R2+2+k))])
kk, r, d, _, _ = gens(5)
Q, A = 4-4*d+kk*r, 12+4*(1+kk)*r+4*(kk-2)*d+kk*(kk-2)*r**2; B = 4+4*r+4*kk*d+2*kk*r*d+kk**2*r**2
Hh = lambda d, k=0: (16+k)+4*r+4*r**2-16*d+16*d**2+16*r*d+kk*(16*d+20*r*d+12*r**2*d+6*r**3-2*r**2)+kk**2*r**2*(4+3*r)      # r stands for R^2
test('Q A - 4(1+k)(1+R^2) B - 2[Q^2 - 8(1+k)(1+R^2)(R^2+d)] = -k H', lambda k: [Q*A-4*(1+kk)*(1+r)*B-2*(Q*Q-8*(1+kk)*(1+r)*(r+d))+kk*Hh(d, k)])
test('H at d = -delta', lambda k: [Hh(-d)-(16+4*r+16*d*(1-kk)+4*(r-2*d)**2-(20+k)*kk*r*d-2*kk*r**2+4*kk**2*r**2+6*kk*r**2*(r-2*d)+3*kk**2*r**3)])
CC, TT, X, Yy, kk = gens(5)                            # beta, T3, Re nu, Im nu, k, with beta^2 = 1+k and T3^2 = 1+R^2
def red(p):
    r = Po({})
    for e, v in p.d.items(): r = r+Po({(e[0] % 2, e[1] % 2, e[2], e[3], e[4]): v})*(1+kk)**(e[0]//2)*(1+X*X+Yy*Yy)**(e[1]//2)
    return r
rho, dd = X*X+Yy*Yy, X*X-Yy*Yy; E = (2+kk*dd)**2+(2*kk*X*Yy)**2; mod = (2*CC-kk*TT*X)**2+(kk*TT*Yy)**2
test('|2 beta - k T3 nu|^2 - |2 + k nu^2|^2 = k (Q - 4 beta T3 p)', lambda k: [red(mod-E-kk*(4-4*dd+kk*rho-(4+k)*CC*TT*X))])
num = (2*X+kk*rho*X)*(2*CC-kk*TT*X)+(-2*Yy+kk*rho*Yy)*kk*TT*Yy; Aa = 12+4*(1+kk)*rho+4*(kk-2)*dd+kk*(kk-2)*rho**2; Bb = 4+4*rho+4*kk*dd+2*kk*rho*dd+kk**2*rho**2
test('2 beta Re[...] - (beta T3 k + p(2-k)) E = k (p A - beta T3 B)', lambda k: [red(2*CC*num-(CC*TT*kk+X*(2-kk))*E-kk*(X*Aa-(1+k)*CC*TT*Bb))])
x2, _ = gens(2)                                        # Step 4: SO(4,4)', t = i, x1 = 0, x2 = x: H_G = -12, H_B = 6, Z = 6
test('t = v = i for the last row: D = 36 (1 - 6 x^2 - 3 x^4) in the direction x_2', lambda k: [-x2*x2*(-12-6*(1+x2*x2))**2+(1+x2*x2)*(6+6*x2*x2)**2-36*(1-(6+k)*x2**2-3*x2**4)])
a, b = gens(2); q2 = b*b-a*a-1; P = b**3+a**3; zA, zG, K = P+3*q2*b, P-3*a*q2, b*b-a*a      # the exception: a = T1, b = T3, T2^2 = q2, g1 = 1, g2 = 0; D to second order against (12P - h + 9P Q/m^2)^2, times powers of m
test('the exception: coefficient of x_1^2', lambda k: [36*P*P+72*P*zG-(18*a*K)**2-216*P*a-(108+k)*((a+b)*b*(b-2*a))**2])
test('the exception: coefficient of x_2^2', lambda k: [36*P*P+72*P*zA-(18*b*K)**2+216*P*b-(108+k)*((a+b)*a*(2*b-a))**2])
# ---------------------------------------------------------------- part 3: another form of the potential, at random rational points
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261228)
class C:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a, s.b = a, b
    def __mul__(s, o): return C(s.a*o.a-s.b*o.b, s.a*o.b+s.b*o.a)
    def __add__(s, o): return C(s.a+o.a, s.b+o.b)
    def k(s, r): return C(s.a*r, s.b*r)
    def cj(s): return C(s.a, -s.b)
    def n2(s): return s.a*s.a+s.b*s.b
def W7(p, c, z):                                      # linear in each of t1, t2, t3, u, v1, v2, v3
    t, u, v = z[:3], z[3], z[4:]; T = t[0]*t[1]*t[2]; X = u*v[0]*v[1]*v[2]; r = T.k(p[0])+(T*X).k(p[3])+X.k(c*p[0])+C(c*p[3])
    for i in range(3): j, k = (i+1) % 3, (i+2) % 3; tt, vv = t[j]*t[k], v[j]*v[k]; r = r+(t[i]*vv).k(p[1])+(t[i]*u*v[i]).k(p[2])+(tt*u*v[i]).k(c*p[1])+(tt*vv).k(c*p[2])
    return r
def V(p, c, t, u, v):
    z = [t, t, t, u, v, v, v]; s = -3*W7(p, c, z).n2()
    for i, m in ((0, 3), (3, 1), (4, 3)): w = list(z); w[i] = w[i].cj(); s += m*W7(p, c, w).n2()
    return s/((2*t.b)**3*2*u.b*(2*v.b)**3)
hy = lambda z: (z.a/z.b, (z.n2()-1)/2/z.b, (z.n2()+1)/2/z.b)
def form(name, c, t, u, v):
    e = TABLE[name][4]; M = 1+c*c; g1, g2 = 2*e*c/M, (1-c*c)/M; T, U, x = hy(t), hy(u), hy(v); P = T[2]**3+g1*T[0]**3+g2*T[1]**3
    va = {'A': -3*g1*T[0], 'B': -3*g2*T[1], 'G': 3*T[2]}; z = {'A': P+3*T[1]*T[2]*(T[1]+g2*T[2]), 'B': P+3*T[0]*T[2]*(T[0]+g1*T[2]), 'G': P-3*T[0]*T[1]*(g2*T[0]+g1*T[1])}
    L = 'AGB' if name in SWAP else 'ABG'; H = [6*(P-va[k]) for k in L]; Z = [6*z[k] for k in L]; chi = (-x[0]**2, -x[1]**2, x[2]**2); l = [H[i]-chi[(i+1) % 3]*Z[(i+2) % 3]-chi[(i+2) % 3]*Z[(i+1) % 3] for i in range(3)]
    return M*(e*(sum(a*b for a, b in zip(chi, H))-12*P)+x[2]*l[2]*U[2]-e*x[0]*l[0]*U[0]-x[1]*l[1]*U[1])/6
rf = lambda: Fr(rnd.randint(-9999, 9999), rnd.randint(1, 99)); rc = lambda: C(rf(), Fr(rnd.randint(1, 9999), rnd.randint(1, 99))); inv = lambda z: C(z.a/z.n2(), z.b/z.n2())
for name, p in list(TABLE.items())+[('SO(7,1)', (2, 2, 2, -2)), ('SO(5,3)', (2, 2, -2, 2))]:
    cl = r1 = r2 = True
    for _ in range(4):
        c = rf()/50; t, u, v = rc(), rc(), rc(); A = V(p[:4], c, t, u, v); r1 &= V(p[:4], c, t, C(-u.a, u.b), C(-v.a, v.b)) == A; r2 &= V(p[:4], c, t, inv(u), inv(v)) == A
        if name in TABLE: cl &= form(name, c, t, u, v) == A
    ok = cl and r1 and r2 == (name in TABLE); ok or bad.append(name)
    print('RESULT %-9s 4 rational points: closed form %s, reflection (-conj u, -conj v) %s, reflection (1/conj u, 1/conj v) %s  %s' % (name, cl if name in TABLE else 'not claimed', r1, r2, 'PASSED' if ok else 'OPEN'))
print('RESULT lines_exact %s, %.0f s' % ('OPEN: %s' % bad if bad else 'PASSED', time.time()-T0)); sys.exit(bool(bad))
