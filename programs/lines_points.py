#!/usr/bin/env python3
"""Critical points on the two lines Re v = 0 and |v| = 1, from the formulas of the paper (floating point).
For every point: gradient and the six masses from the full potential of the superpotential (W), without the formulas that gave the point; the mean of the
second derivatives in the two real directions of the known N = 1 condition (positive: that condition says nothing), for both singlet gravitini.
The values are compared with the table of Section 9 of the paper; the table was made from earlier runs of the same formulas, so this only shows that nothing has changed. Controls: a wrong equation for a family, a wrong position of u, and the exception of Theorem 2,
at which the test for a negative eigenvalue must find none.   Prints RESULT ... PASSED or OPEN; exit code 1 if anything is open."""
import sys, time
import numpy as np
T0 = time.time(); bad = []
def say(name, ok, extra=''): print('RESULT %-70s %s %s' % (name, 'PASSED' if ok else 'OPEN', extra), flush=True); ok or bad.append(name)
G = {'SO(8)': (2, 2, 2, 2), 'SO(6,2)': (-2, 2, 2, -2), 'SO(4,4)': (2, 2, -2, -2), "SO(4,4)'": (-2, 2, -2, 2)}
def W(p, c, t, tb, u, v, vb):                         # one of the three factors t is replaced by tb, one of the three factors v by vb
    m = lambda z, w, k: {0: 1, 1: (2*z+w)/3, 2: (z*z+2*z*w)/3, 3: z*z*w}[k]; T = lambda k: m(t, tb, k); X = lambda k: m(v, vb, k)
    return p[0]*T(3)+3*p[1]*T(1)*X(2)+3*p[2]*T(1)*u*X(1)+p[3]*T(3)*u*X(3)+c*(p[0]*u*X(3)+3*p[1]*T(2)*u*X(1)+3*p[2]*T(2)*X(2)+p[3])
a2 = lambda z: abs(z)**2; eK = lambda t, u, v: 1/((2*t.imag)**3*2*u.imag*(2*v.imag)**3)
def parts(p, c, t, u, v): return np.array([3*a2(W(p, c, t, np.conj(t), u, v, v)), a2(W(p, c, t, t, np.conj(u), v, v)), 3*a2(W(p, c, t, t, u, v, np.conj(v)))])
def V(p, c, t, u, v): q = parts(p, c, t, u, v); return (q[0]+q[1]+q[2]-3*a2(W(p, c, t, t, u, v, v)))*eK(t, u, v)
inv = lambda a, b: (a+1j)/(np.sqrt(1+a*a+b*b)-b)       # the point z with Re z/Im z = a, (|z|^2-1)/(2 Im z) = b
St = [(-2, 1/12), (-1, -2/3), (1, 2/3), (2, -1/12)]; W2 = np.array([x*y for _, x in St for _, y in St]); D2 = [(i, j) for i, _ in St for j, _ in St]
def matrix(p, c, z0, h=2e-3):                         # gradient and second derivatives in canonically normalised coordinates
    E = np.eye(6); f = lambda q: V(p, c, *[z.real+z.imag*(q[2*i]*np.sqrt(2/n)+1j*np.exp(q[2*i+1]*np.sqrt(2/n))) for i, (z, n) in enumerate(zip(z0, (3, 1, 3)))]); H = np.zeros((6, 6)); g = np.zeros(6)
    for i in range(6):
        g[i] = sum(w*f(a*h*E[i]) for a, w in St)/h
        for j in range(i, 6): H[i, j] = H[j, i] = W2@f(np.array([a*h*E[i]+b*h*E[j] for a, b in D2]).T)/h/h
    return V(p, c, *z0), abs(g).max(), np.linalg.eigvalsh(H)
def mean(p, c, t, u, v):                              # (2 m^2 - R (3 m^2 + V))/V with R = 2 sum |f_I|^4/n_I, for both gravitini
    r = []
    for a, b in ((u, v), (np.conj(u), np.conj(v))):
        q = parts(p, c, t, a, b)*eK(t, u, v); m2 = a2(W(p, c, t, t, a, b, b))*eK(t, u, v); V0 = q.sum()-3*m2; f = q/q.sum(); r.append((2*m2-2*(f*f/np.array([3, 1, 3])).sum()*(3*m2+V0))/V0)
    return r
def root(g, k=(2, 0, -3)):                            # g (3r - 2 r^3) = 1, smallest positive root
    q = [z.real for z in np.roots([k[0], 0, k[2], 1/abs(g)]) if abs(z.imag) < 1e-9 and z.real > 0]; return min(q) if q else np.nan
gam = lambda c, e: (2*e*c/(1+c*c), (1-c*c)/(1+c*c))
def kind2(c, k=(2, 0, -3)): r = root(gam(c, -1)[1], k); U0 = (1+2*r*r)/(1-2*r*r); return (0, -np.sign(gam(c, -1)[1])*r/np.sqrt(1-r*r)), (0, 0), (np.sqrt(U0*U0-1), 0)
def kind3(c, s=1): r = root(gam(c, -1)[0]); x = np.sqrt(2*r*r/(1-2*r*r)); return (-np.sign(gam(c, -1)[0])*r/np.sqrt(1-r*r), 0), (x, 0), (s*x, 0)
def newton(F, q, e=1e-6):
    for _ in range(60):
        J = np.array([(F(q+e*d)-F(q-e*d))/(2*e) for d in np.eye(len(q))]).T; s = np.linalg.solve(J, F(q)); q = q-s*min(1, .4/(abs(s).max()+1e-300))
        if abs(s).max() < 1e-13: break
    return q
def kind4(c, start):                                  # Lambda = 0 and the two derivatives in t for J = 0; unknowns T1, T2, y = x_1^2
    g1, g2 = gam(c, -1)
    def L(T1, T2): T3 = np.sqrt(1+T1**2+T2**2); P = T3**3+g2*T2**3+g1*T1**3; a, b, z = P+3*g1*T1, P+3*g2*T2, P-3*T1*T2*(g2*T1+g1*T2); return a*a+b*b+z*z-2*(a*b+a*z+b*z), P, a, b, z
    def F(q): T1, T2, y = q; l, P, a, b, z = L(T1, T2); d1, d2 = L(T1+1e-20j, T2), L(T1, T2+1e-20j); h = b-y*(a-b); return np.array([l.real, 4*h*d1[1].imag*1e20-y*(1+y)*d1[0].imag*1e20, 4*h*d2[1].imag*1e20-y*(1+y)*d2[0].imag*1e20])
    T1, T2, y = newton(F, np.array(start, float)); _, P, a, b, z = L(T1, T2); x = np.sqrt(y); la, l3 = a-(1+y)*z, b+y*z; X0, X1 = np.sqrt(1+y)*l3, x*la; return (T1, T2), (x, 0), (-X1/np.sqrt(X0*X0-X1*X1), 0)      # e = -1: X = (x3 l3, -x1 l1), U = X/s
def red(T, c): g1, g2 = gam(c, 1); R2 = T[0]**2+T[1]**2; y = 3*((1+R2)**1.5+(g1*T[0]+g2*T[1])*(R2+2)); va, v3 = -3*g1*T[0], -3*g2*T[1]; return y, va, v3, -((y+va+v3)**2-4*va*v3)/(2*y)
def kind5(c, start):                                  # type II: critical points of a function of T1, T2
    F = lambda T: np.array([red(T+1e-20j*d, c)[3].imag*1e20 for d in np.eye(2)]); T = newton(F, np.array(start, float)); y, va, v3, _ = red(T, c); be = (v3-va)/y; x = np.sqrt((be-1)/2); return tuple(T), (x, 0), (-(1+2*be)*x, 0)
r2 = np.sqrt(2)-1; ph = np.sqrt(5); T1 = np.sqrt((ph-1)/4); x2 = (-1+np.sqrt(1+(ph+1)))/2; gold = (T1, -T1), (np.sqrt(x2), 0), (np.sqrt(x2)*(3+4*x2), 0); S62 = {1.: (-2.0137, 0), .9: (-2.0753, -.2978), .8: (-2.6236, -.7655), .775: (-3.7058, -1.1318), .77: (-4.8302, -1.43)}
O = (0, 0), (0, 0), (0, 0)
LIST = [('(i)', n, c, O, 2., lo, m) for n, lo, m in (('SO(4,4)', (-2, -2), -2.), ("SO(4,4)'", (-2, 1), -.5)) for c in (0., .3, 1.)]      # kind, theory, c, point, and the values printed in the paper: V/(1+c^2), two lowest m^2/V, mean/V
LIST += [('(ii)', "SO(4,4)'", c, kind2(c), *w) for c, w in ((0., (2.3599, (-1.652, -1.155), -.451)), (.3, (2.6476, (-1.314, -.991), -.242)), (.36, (None, None, .023)), (.375, (None, None, .177)), (.4, (3.4030, (-.494, -.404), .866)))]
LIST += [('(iii)', "SO(4,4)'", c, kind3(c), *w) for c, w in ((.45, (3.0887, (-.708, -.204), .547)), (.5, (2.7713, (-1., -.915), .067)), (.7, (2.4329, (-1.542, -1.115), -.292)), (.9, (2.3657, (-1.627, -1.152), -.353)))]
LIST += [('(iv)', "SO(4,4)'", r2, gold, 3.6305, (-1.285, -.507), -.099), ('(iv)', "SO(4,4)'", .41, kind4(.41, (.5012, -.6061, .392)), 3.6243, (-1.277, -.553), -.104), ('(iv)', "SO(4,4)'", .41, kind4(.41, (.1312, -.8631, .0188)), 3.7593, (-.946, -.202), 1.414)]
LIST += [('(iv)', "SO(4,4)'", c, kind4(c, q), None, None, None) for c, q in ((.405, (.4036, -.6792, .2241)), (.405, (.2521, -.7761, .0760)), (.42, (.6254, -.4776, .7829)))]
LIST += [('(v)', 'SO(6,2)', c, kind5(c, S62[c]), *w) for c, w in ((1., (2.5495, (-3.786, -.141), -1.191)), (.9, (2.1675, (-4.205, .052), -1.224)), (.8, (.8506, (-9.435, 1.391), -.464)), (.775, (.2790, (-33.05, 1.549), 12.1)), (.77, (.1234, (-90.23, 1.673), 54.9)))]
print('kind  theory     c        T1       T2       x_a      U_a     V/(1+c^2)  gradient | m^2/V | mean/V for both gravitini'); worst = 0; same = neg = True
near = lambda a, b: abs(a-b) <= 6e-3*max(1, abs(b)) if abs(b) > 10 else abs(a-b) <= 6e-4
for kind, name, c, (T, x, U), v0, lo, m0 in LIST:
    p = G[name]; z = inv(*map(float, T)), inv(*map(float, U)), inv(*map(float, x)); V0, g, m = matrix(p, c, z); m = m/V0; k = mean(p, c, *z); worst = max(worst, g/(1+V0)); neg &= V0 > 0 and m[0] < -1e-3
    good = (v0 is None or near(V0/(1+c*c), v0)) and (lo is None or near(m[0], lo[0]) and near(m[1], lo[1])) and (m0 is None or near(k[0], m0) or abs(m0) > 10 and abs(k[0]-m0) < .06) and abs(k[0]-k[1]) < 1e-6*(1+abs(k[0])); same &= good
    print('%-5s %-9s %.5f %8.4f %8.4f %8.4f %8.4f  %9.5f  %.0e | %s | %8.3f %8.3f%s' % (kind, name, c, *T, x[0], U[0], V0/(1+c*c), g, ' '.join('%7.3f' % w for w in m), *k, '' if good else '   DIFFERS FROM THE PAPER'))
say('all are critical points of the full potential', worst < 1e-5, 'largest gradient/(1+V) %.0e' % worst); say('all have V > 0 and a negative mass squared', neg); say('values printed in the paper (table and Section 1.3)', same)
# where the known condition stops: the mean changes its sign
def cross(f, lo, hi):
    a = f(lo)
    for _ in range(40): mid = (lo+hi)/2; lo, hi, a = (mid, hi, f(mid)) if f(mid)*a > 0 else (lo, mid, a)
    return lo
at = lambda name, c, q: mean(G[name], c, inv(*map(float, q[0])), inv(*map(float, q[2])), inv(*map(float, q[1])))[0]
print('the mean changes its sign at c = %.4f in family (ii), c = %.4f in family (iii), c = %.4f in family (v)' % (cross(lambda c: at("SO(4,4)'", c, kind2(c)), .3, .4), cross(lambda c: at("SO(4,4)'", c, kind3(c)), .5, .7), cross(lambda c: at('SO(6,2)', c, kind5(c, S62[.8])), .78, .8)))
# second derivative along the line in family (v): formula -4 x^2 Lambda (1+c^2)/(6 s) against the potential with u at its minimum
def Vhat(p, c, t, v): f = lambda a, b: V(p, c, t, inv(a, b), v); w = np.sqrt(2); a, b, d, e, o = f(1., 0.), f(-1., 0.), f(0., 1.), f(0., -1.), f(0., 0.); X1, X2 = (a-b)/2, (d-e)/2; X0 = ((a+b)/2-o)/(w-1); return o-X0+np.sqrt(X0**2-X1**2-X2**2)
err = 0
for c in (1., .8, .775):
    T, x, U = kind5(c, S62[c]); y, va, v3, _ = red(np.array(T), c); g1, g2 = gam(c, 1); T3 = np.sqrt(1+T[0]**2+T[1]**2); P = T3**3+g2*T[1]**3+g1*T[0]**3; a, b = 6*(P-va), 6*(P-v3); Z = 2*(a+b)-6*y; L = a*a+b*b+Z*Z-2*(a*b+a*Z+b*Z); s = abs(a+b-6*y)/2; h = 1e-3; t = inv(*T)
    num = (Vhat(G['SO(6,2)'], c, t, inv(x[0]+h, 0.))-2*Vhat(G['SO(6,2)'], c, t, inv(x[0], 0.))+Vhat(G['SO(6,2)'], c, t, inv(x[0]-h, 0.)))/h/h; ex = -4*x[0]**2*L*(1+c*c)/(6*s); err = max(err, abs(num/ex-1)); print('    SO(6,2) c = %.3f: second derivative along the line %.4f, by the formula %.4f' % (c, num, ex))
say('second derivative along the line, family (v)', err < 1e-3, 'relative error %.0e' % err)
# the exception: SO(6,2), c = 1, u = v = i
low, err = 0, 0; p = G['SO(6,2)']
for T in ((.7, -.4), (0., .8), (3**-.5, 0.), (-1.3, .6)):
    t = inv(*T); V0, g, m = matrix(p, 1., (t, 1j, 1j)); low = min(low, m[0]/m[-1]); err = max(err, abs(V0), g); T3 = np.sqrt(1+T[0]**2+T[1]**2); r = T[0]/T3; q = 1-r+r*r; P = T3**3+T[0]**3; h = 1e-2
    for i, w in ((0, (1-2*r)**2), (1, r*r*(2-r)**2)):
        f = lambda s: Vhat(p, 1., t, inv(*((s, 0.) if i == 0 else (0., s)))); num = (16*(f(h)+f(-h))-(f(2*h)+f(-2*h))-30*f(0.))/12/h/h; err = max(err, abs(num-2*3*P/q**2*w)/(1+P)*1e-3)
    print('    exception, T = (%.3f, %.3f): V = %.0e, gradient %.0e, eigenvalues %s' % (*T, V0, g, ' '.join('%.3f' % k for k in m)))
say('the exception: V = 0, critical, Lemma on the second derivatives', err < 1e-6, '%.0e' % err); say('control: the test finds no negative eigenvalue at the exception', low > -1e-6, 'lowest/largest %.0e' % low)
T, x, U = kind2(0.3, (1, 0, -3)); g1 = matrix(G["SO(4,4)'"], .3, (inv(*map(float, T)), inv(*map(float, U)), 1j))[1]; T, x, U = kind3(.5, -1); g2 = matrix(G["SO(4,4)'"], .5, (inv(*map(float, T)), inv(*map(float, U)), inv(*map(float, x))))[1]
say('control: 3r - r^3 in place of 3r - 2r^3, and u = -conj v, are not critical', g1 > 1e-2 and g2 > 1e-2, 'gradients %.2f, %.2f' % (g1, g2))
print('RESULT lines_points %s, %.0f s' % ('OPEN: %s' % bad if bad else 'PASSED', time.time()-T0)); sys.exit(bool(bad))
