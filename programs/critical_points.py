#!/usr/bin/env python3
"""Numerical search (floating point, not a proof): critical points with V > 0 of the six-scalar model of Guarino, arXiv:1508.05055, (46)-(51),
for SO(8), SO(6,2), SO(4,4) (two choices of the Z2, see potential_exact.py), at several values of the dyonic parameter c. For every point: V, the six masses m^2/V in units with M_Planck = 1,
Pi = 27 chi_1 chi_2 chi_3 and the number N of the paper. Theorem 4 of the paper says: Pi != 0 and N < 4 imply a negative mass squared, for either sign of V; this is tested here, also at points with V < 0 (not printed).
usage: critical_points.py [STARTS] [SEED]      Prints RESULT ... PASSED or OPEN; exit code 1 if a point contradicts the paper."""
import sys, time
import numpy as np
T0 = time.time(); STARTS = int(sys.argv[1]) if len(sys.argv) > 1 else 60; rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
P = {'SO(8)': (2, 2, 2, 2), 'SO(6,2)': (-2, 2, 2, -2), 'SO(4,4)': (2, 2, -2, -2), "SO(4,4)'": (-2, 2, -2, 2)}; n = np.array([3, 1, 3.])
def pot(p, c, q):                                     # q = (x1, l1, x2, l2, x3, l3), Phi_I = x_I + i exp(l_I); arrays of shape (..., 6)
    a, b, d = [q[..., 2*i]+1j*np.exp(q[..., 2*i+1]) for i in range(3)]
    w = p[0]*a**3+3*p[1]*a*d*d+3*p[2]*a*b*d+p[3]*a**3*b*d**3+c*(p[0]*b*d**3+3*p[1]*a*a*b*d+3*p[2]*a*a*d*d+p[3])
    g = (3*p[0]*a*a+3*p[1]*d*d+3*p[2]*b*d+3*p[3]*a*a*b*d**3+c*(6*p[1]*a*b*d+6*p[2]*a*d*d), 3*p[2]*a*d+p[3]*a**3*d**3+c*(p[0]*d**3+3*p[1]*a*a*d), 6*p[1]*a*d+3*p[2]*a*b+3*p[3]*a**3*b*d*d+c*(3*p[0]*b*d*d+3*p[1]*a*a*b+6*p[2]*a*a*d))
    s = -3*abs(w)**2; y = [np.exp(q[..., 2*i+1]) for i in range(3)]
    for i in range(3): s = s+abs(g[i]-n[i]*w/(2j*y[i]))**2*4*y[i]**2/n[i]
    return s/((2*y[0])**3*2*y[1]*(2*y[2])**3)
E6 = np.eye(6); ST = np.array([1, -1, 2, -2.]); CO = np.array([8, -8, -1, 1.])/12              # fourth-order differences
def frame(q): f = np.ones(q.shape); f[..., ::2] = np.exp(q[..., 1::2]); return f                # orthonormal directions of dx^2/y^2 + (dy/y)^2 for each plane
def grad(p, c, q, h=1e-4): f = frame(q); D = h*ST[:, None, None]*E6*f[..., None, None, :]; return np.tensordot(pot(p, c, q[..., None, None, :]+D), CO, axes=([-2], [0]))/h
def jac(p, c, q, h=1e-4): D = h*ST[:, None, None]*E6*frame(q); return np.tensordot(CO, grad(p, c, q+D), axes=(0, 0))/h
def newton(p, c, q):
    lam = 1e-2; g = grad(p, c, q); f = g@g
    for _ in range(60):
        J = jac(p, c, q); s = np.linalg.solve(J@J.T+lam*np.trace(J@J.T)/6*E6+1e-300*E6, J@g); s *= min(1, 1.5/np.abs(s).max()); q1 = q-s*frame(q); g1 = grad(p, c, q1); f1 = g1@g1
        if np.isfinite(f1) and f1 < f: q, g, f, lam = q1, g1, f1, max(lam/8, 1e-14)
        else: lam *= 6
        if np.sqrt(f) < 1e-9*(1+abs(pot(p, c, q))) or lam > 1e6 or np.abs(q[1::2]).max() > 6: break
    return q, np.sqrt(f)/(1e-300+abs(pot(p, c, q)))
def number_N(name, c, q):                             # N = sum |b_a|^2/(6 |sig|^2), formulas of the paper
    k = -c if name.startswith('SO(4,4)') else c; t = q[0]+1j*np.exp(q[1]); y = t.imag; W = np.array([[0, 2*k, 2, 0], [3, -k, -1, 3*k], [-3, -k, -1, -3*k]])/2
    b = [w[0]*t*t*t.conjugate()+w[1]*(t*t+2*t*t.conjugate())+w[2]*(2*t+t.conjugate())+w[3] for w in W]; return sum(abs(z)**2 for z in b)/y**2/(6*abs(k*t-1)**2)
bad = total = neg = gen = big = 0
print('group      c      V          m^2/V of the six scalars                                      Pi         N')
for name, p in P.items():
    for c in {'SO(8)': (0., .5, 1.), 'SO(6,2)': (0., .6, .65, .7, .8, .9, 1.), 'SO(4,4)': (0., .2, .7, 1.), "SO(4,4)'": (0., .2, .35, .4)}[name]:
        found = []
        for k in range(STARTS):
            q = np.empty(6); q[::2] = rng.normal(size=3)*1.0; q[1::2] = rng.normal(size=3)*.7
            for _ in range(200 if k % 3 else 0):          # two of three starts at a point with V > 0, if there is one
                if pot(p, c, q) > 0: break
                q[::2] = rng.normal(size=3)*1.5; q[1::2] = rng.normal(size=3)*.8
            q, r = newton(p, c, q); v = float(pot(p, c, q))
            if not (r < 1e-7 and abs(v) > 1e-6): continue
            y3 = np.exp(q[5]); a2 = q[4]**2+y3**2; Pi = 27*(q[4]/y3)**2*((a2-1)/2/y3)**2*((a2+1)/2/y3)**2; H = jac(p, c, q)
            # kinetic terms n_I/4 (dl^2 + dx^2/y^2) with R/2: m^2 = (2/n_I) x second derivative along unit directions
            s = np.sqrt(2/np.repeat(n, 2)); m = np.sort(np.linalg.eigvalsh(((H+H.T)/2)*np.outer(s, s))/abs(v)); N = number_N(name, c, q); gen += Pi > 1e-6; total += v > 0; neg += v < 0
            if Pi > 1e-6 and N < 4 and m[0] > -1e-6: bad += 1; print('CONTRADICTION', name, c, q)
            if Pi > 1e-6 and N >= 4: big += 1; bad += v > 0; v < 0 or print('POINT WITH V > 0, N >= 4', name, c, v, N)
            if v < 0: continue
            key = (round(v, 4), round(N, 3))
            if key not in [k for k, _ in found]: found.append((key, (v, m, Pi, N)))
        for _, (v, m, Pi, N) in sorted(found, key=lambda x: x[0])[:6]: print('%-9s %.3f %9.5f  [%s] %9.2e  %.4f' % (name, c, v, ' '.join('%7.3f' % x for x in m), Pi, N))
        if not found: print('%-9s %.3f  no point with V > 0 found' % (name, c))
print('RESULT numerical search %s: %d hits with V > 0, %d with V < 0, %d of all with Pi != 0, %d of these with N >= 4; %d against the paper, %.0f s' % ('OPEN' if bad else 'PASSED', total, neg, gen, big, bad, time.time()-T0)); sys.exit(bool(bad))
