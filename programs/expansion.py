#!/usr/bin/env python3
"""Theorem 6 of the paper by full expansion with integer coefficients (no random numbers): for SO(8), SO(6,2), SO(4,4) and every c, the N = 1 potential of the
superpotential printed in arXiv:1508.05055, (46)-(51), is  V = (|sig|^2/6) [e(h-4p0) + X.U],  X.X = D = sum chi_a l_a^2.
Then the formulas of Lemma 7 in the variables theta, xi, zeta.
Variables: c, t = x+iy, v = r+is, u = a+ib. Needs python-flint. Prints RESULT ... PASSED or OPEN; exit code 1 if anything is open."""
import sys, time
import flint
T0 = time.time(); ctx = flint.fmpz_mpoly_ctx.get(('c', 'x', 'y', 'r', 's', 'a', 'b'), 'lex'); c, x, y, r, s, a, b = ctx.gens(); one = ctx.constant(1); zero = ctx.constant(0); bad = 0
class C:                                              # re + i im
    def __init__(p, re, im): p.re, p.im = re, im
    def __add__(p, q): return C(p.re+q.re, p.im+q.im)
    def __mul__(p, q): return C(p.re*q.re-p.im*q.im, p.re*q.im+p.im*q.re) if isinstance(q, C) else C(p.re*q, p.im*q)
    __rmul__ = __mul__
    def conj(p): return C(p.re, -p.im)
    def norm(p): return p.re*p.re+p.im*p.im
def summ(*l):
    q = l[0]
    for z in l[1:]: q = q+z
    return q
P = {'SO(8)': (2, 2, 2, 2), 'SO(6,2)': (-2, 2, 2, -2), 'SO(4,4)': (2, 2, -2, -2), "SO(4,4)'": (-2, 2, -2, 2)}      # the last line is not in Table I: the other choice of the Z2
def six_V(p):                                         # 6 (2y)^3 (2b) (2s)^3 V, a polynomial
    t, u, v = C(x, y), C(a, b), C(r, s); k = one*1; t2, v2, tv, uv = t*t, v*v, t*v, u*v; t3 = t2*t; v3 = v2*v; K = lambda n: C(ctx.constant(n), zero)
    W = summ(K(p[0])*t3, K(3*p[1])*(t*v2), K(3*p[2])*(tv*u), K(p[3])*(t3*(u*v3)))+summ(K(p[0])*(u*v3), K(3*p[1])*(t2*uv), K(3*p[2])*(t2*v2), K(p[3]))*c
    W1 = summ(K(3*p[0])*t2, K(3*p[1])*v2, K(3*p[2])*uv, K(3*p[3])*(t2*(u*v3)))+summ(K(6*p[1])*(t*uv), K(6*p[2])*(t*v2))*c
    W2 = summ(K(3*p[2])*tv, K(p[3])*(t3*v3))+summ(K(p[0])*v3, K(3*p[1])*(t2*v))*c
    W3 = summ(K(6*p[1])*tv, K(3*p[2])*(t*u), K(3*p[3])*(t3*(u*v2)))+summ(K(3*p[0])*(u*v2), K(3*p[1])*(t2*u), K(6*p[2])*(t2*v))*c
    tot = -18*W.norm()                                # n |2i Im W_I/n - W|^2 = |2i Im W_I - n W|^2/n
    for n, im, G in ((3, y, W1), (1, b, W2), (3, s, W3)): tot = tot+(6//n)*(G*C(zero, 2*im)+W*(-n)).norm()
    return tot
def in_u(q):                                          # coefficients of a^i b^j
    out = {}
    for e, k in q.to_dict().items(): out.setdefault((int(e[5]), int(e[6])), {})[tuple(int(z) for z in e[:5])+(0, 0)] = k
    return {k: ctx.from_dict(d) for k, d in out.items()}
def three(name, spoil=0):                             # everything times powers of y and s: b, A ~ y^(-3/2), sig ~ y^(-1/2), chi ~ 1/(4 s^2)
    split = name.startswith('SO(4,4)'); e = -1 if split else 1; k = -c if split else c; t = C(x, y); tb = t.conj(); order = (0, 2, 1) if name in ('SO(6,2)', "SO(4,4)'") else (0, 1, 2)
    w = [[(0, 2*k, 2*one, 0*one), (3*one, -k, -one, 3*k), (-3*one, -k, -one, -3*k)][j] for j in order]
    def pol(q, X, Y, Z): q = [one*z if isinstance(z, int) else z for z in q]; return summ(X*Y*Z*q[0], (X*Y+Y*Z+Z*X)*q[1], (X+Y+Z)*q[2], C(q[3], zero))        # twice the polarised form
    A = [pol(q, t, t, t) for q in w]; B = [pol(q, t, t, tb) for q in w]; sg = C(-k*y*y*2, (k*x-1)*y*2)                                                             # twice sig y^(3/2) = i (k t-1) y
    p24 = A[0].norm()+A[1].norm()+A[2].norm(); bb = [z.norm() for z in B]; Sb = bb[0]+bb[1]+bb[2]                                                              # p24 = 24 y^3 p0
    v = [((z+sg)*sg.conj()).re for z in B]; n6 = [2*Sb-3*z for z in bb]                                                                                         # 4 y^3 v_a, 24 y^3 n_a
    Z = [(4+spoil)*q+12*z for q, z in zip(n6, v)]; H = [2*p24-36*z for z in v]                                                                                   # 24 y^3 Z_a, 24 y^3 H_a
    m = r*r+s*s; chi = [-4*r*r, -(m-1)*(m-1), (m+1)*(m+1)]; f = 4*s*s; l = [f*H[i]-chi[(i+1) % 3]*Z[(i+2) % 3]-chi[(i+2) % 3]*Z[(i+1) % 3] for i in range(3)]
    return e*(chi[0]*H[0]+chi[1]*H[1]+chi[2]*H[2]-4*f*p24), chi[0]*l[0]*l[0]+chi[1]*l[1]*l[1]+chi[2]*l[2]*l[2]                                                   # 96 y^3 s^2 e(h-4p0), 24^2 64 y^6 s^6 D
for name, p in P.items():
    q = in_u(six_V(p)); ok = set(q) <= {(0, 0), (0, 1), (1, 0), (2, 0), (0, 2)}; g = lambda i, j: q.get((i, j), zero); ok = ok and g(2, 0)-g(0, 2) == zero
    Z, X0, X1, X2 = g(0, 1), g(0, 0)+g(2, 0), g(1, 0), g(2, 0)-g(0, 0)                                                                                          # q/b = Z + X0 (1+|u|^2)/(2b) + X1 a/b + X2 (|u|^2-1)/(2b)
    # 6V 128 y^3 b s^3 = q,  so  6 V 128 y^3 s^3 = Z + X.U ;  claim: = |sig|^2-free form  128 y^3 s^3 [e(h-4p0) + X'.U]
    z3, d3 = three(name); ok1 = 96*Z == 128*s*z3; D = X0*X0-X1*X1-X2*X2; ok2 = 24*24*64*D == 128*128*d3; z4, d4 = three(name, 1); ctl = 24*24*64*D != 128*128*d4
    good = ok and ok1 and ok2 and ctl; bad += not good; print('RESULT expansion %-8s %s  linear in U: %s, Z: %s, X.X = D: %s (%d terms), control with 4n -> 5n rejected: %s' % (name, 'PASSED' if good else 'OPEN', ok, ok1, ok2, len(d3.to_dict()), ctl))
# ---- Lemma 7: N, p0 = N+2, the equation (E) in (theta, xi); r3 = sqrt 3 is a variable that is reduced by r3^2 = 3
ct2 = flint.fmpz_mpoly_ctx.get(('w', 'k', 'x', 'y'), 'lex'); w, k, x_, y_ = ct2.gens(); o2 = ct2.constant(1)
def red(q, W):                                        # q modulo W^2 = 3, W the first variable
    g = q.context().gens(); r = q
    while True:
        d = r.to_dict(); hi = {e: c_ for e, c_ in d.items() if e[0] >= 2}
        if not hi: return r
        lo = {e: c_ for e, c_ in d.items() if e[0] < 2}; out = dict(lo)
        for e, c_ in hi.items(): e1 = (e[0]-2,)+tuple(e[1:]); out[e1] = out.get(e1, 0)+3*c_
        r = q.context().from_dict({e: c_ for e, c_ in out.items() if c_ != 0})
def scal(z, n): return C(z.re*n, z.im*n)
def lemma5(order, spoil=0):
    t = C(x_, y_); tb = t.conj(); W3 = [[(0*o2, 2*k, 2*o2, 0*o2), (3*o2, -k, -o2, 3*k), (-3*o2, -k, -o2, -3*k)][j] for j in order]
    pol = lambda q, X, Y, Z: summ(X*Y*Z*q[0], (X*Y+Y*Z+Z*X)*q[1], (X+Y+Z)*q[2], C(q[3], 0*o2)); Bt = [pol(q, t, t, tb) for q in W3]; At = [pol(q, t, t, t) for q in W3]; sg = C(-2*k*y_*y_, 2*(k*x_-1)*y_); S = sg.norm()
    Sb = sum((z.norm() for z in Bt[1:]), Bt[0].norm()); Sa = sum((z.norm() for z in At[1:]), At[0].norm()); t2 = t*t; tt = t.norm(); P1 = C(k*(t2.re+2*tt)+3*x_, k*t2.im+y_); P2 = C((t2*tb).re+k, (t2*tb).im)
    ok = Sb == 6*(P1.norm()+3*P2.norm()) and Sa == Sb+12*S                                     # 24 y^3 N |sig|^2 = Sb, 24 y^3 |sig|^2 (N+2) = Sa, 4 y^2 |k t-1|^2 N = |P1|^2+3|P2|^2
    m = [C(2*o2, 0*o2), C(-o2, w), C(-o2, -w)]; be = [z*sg.conj() for z in Bt]                # twice the cube roots of unity; be_a = b_a conj(sig) x common factor S/|b/sig|
    th = summ(*[scal(m[i], be[i].re) for i in range(3)]); xi = summ(*[C(-m[i].im*be[i].im, m[i].re*be[i].im) for i in range(3)])            # 6 S theta, 6 S xi
    a2, x2 = th.norm(), xi.norm(); j = th.re*xi.re+th.im*xi.im; g = xi*xi+scal(th*th, -1); rg = (th*g).re; f = 6*S     # E: 2 Re(theta g) = N+1-8j^2-4|theta|^2, times f^4
    eq = 2*rg*f-((a2+x2)*f*f+f*f*f*f-(8+spoil)*j*j-4*a2*f*f); return ok, len(red(eq, w).to_dict()) == 0
r1, r2, r3 = lemma5((0, 1, 2)), lemma5((0, 2, 1)), lemma5((0, 1, 2), 1); good = all(r1) and all(r2) and not r3[1]; bad += not good
print('RESULT expansion N, p0 = N+2 and equation (E), both orders of the labels %s, control with 8 -> 9 rejected: %s' % ('PASSED' if good else 'OPEN', not r3[1]))
# ---- Lemma 7: D = h^2+(8/3)F on (E). Variables theta = a+ib, xi = c+id, zeta = p+iq; the difference is a multiple of (E)
ct3 = flint.fmpz_mpoly_ctx.get(('w', 'a', 'b', 'c', 'd', 'p', 'q'), 'lex'); w, a_, b_, c_, d_, p_, q_ = ct3.gens(); o3 = ct3.constant(1); th, xi, ze = C(a_, b_), C(c_, d_), C(p_, q_); m = [C(2*o3, 0*o3), C(-o3, w), C(-o3, -w)]
g = xi*xi+scal(th*th, -1); A2 = th.norm(); N = A2+xi.norm(); j = a_*c_+b_*d_; Q_ = A2+j*j; q0 = 16*j*j+4*A2-1; rho = (N-1)*(N-1)-36*Q_; gc = g.conj(); one3 = C(o3, 0*o3)
mu = summ(gc*gc, scal(th*gc, -4), scal(th*th, -32), scal(th.conj(), -12*N), scal(g, 6*o3)); z2 = ze*ze; F = q0*((z2*ze).re-1)+rho*(ze.norm()-1)+(mu*(z2+scal(ze.conj(), -1))).re
chi = [o3+(m[i]*ze).re for i in range(3)]; v = [o3+(m[i].conj()*th).re for i in range(3)]; n2 = [2*N+(m[i]*g).re for i in range(3)]; Z = [2*n2[i]+2*v[i] for i in range(3)]; H = [2*N+4-6*v[i] for i in range(3)]        # 3 chi_a, v_a, 2 n_a, Z_a, H_a
l = [3*H[i]-chi[(i+1) % 3]*Z[(i+2) % 3]-chi[(i+2) % 3]*Z[(i+1) % 3] for i in range(3)]; D27 = sum((chi[i]*l[i]*l[i] for i in range(1, 3)), chi[0]*l[0]*l[0]); h3 = sum((chi[i]*H[i] for i in range(1, 3)), chi[0]*H[0]); h = 2*(N-1)-12*(th*ze).re
E_ = 2*(th*g).re-(N+1-8*j*j-4*A2); d1 = red(h3-3*h, w); d2 = red(D27-27*h*h-72*F, w); quo, rem = divmod(d2, E_); good = len(d1.to_dict()) == 0 and len(rem.to_dict()) == 0; quo2, rem2 = divmod(d2+ct3.constant(1)*q0, E_); ctl = len(rem2.to_dict()) > 0; bad += not (good and ctl)
print('RESULT expansion h, and D-h^2-(8/3)F = (E) times a polynomial with %d terms %s, control with q changed rejected: %s' % (len(quo.to_dict()), 'PASSED' if good and ctl else 'OPEN', ctl))
print('%s: expansion.py, %.0f s' % ('OPEN' if bad else 'ALL PASSED', time.time()-T0)); sys.exit(bool(bad))
