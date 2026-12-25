#!/usr/bin/env python3
"""Numerical search for critical points with V > 0 on the two lines Re v = 0 and |v| = 1 (floating point; a search, not a proof of completeness).
Part A uses only the superpotential (W): the potential is restricted to the points that one of the two reflections fixes (Re v = Re u = 0, or |v| = |u| = 1),
        four real variables; critical points there are critical points of the full potential. For each point the full 6 x 6 matrix is computed.
Part B uses the reduced functions of T1, T2 of Section 4 for SO(6,2), types I and II with beta > 1: type I must give nothing (Lemma 11), type II one family.
Controls: the known points must be found (hit rate printed), and the test for a negative eigenvalue must find none at the exception of Theorem 1.
usage: lines_search.py [STARTS] [SEED]     Prints RESULT ... PASSED or OPEN; exit code 1 if a point without a negative eigenvalue or of type I is found, or a control fails."""
import sys, time
import numpy as np
T0 = time.time(); NS = int(sys.argv[1]) if len(sys.argv) > 1 else 200; SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1; bad = []
def say(name, ok, extra=''): print('RESULT %-66s %s %s' % (name, 'PASSED' if ok else 'OPEN', extra), flush=True); ok or bad.append(name)
P = {'SO(8)': (2, 2, 2, 2), 'SO(6,2)': (-2, 2, 2, -2), 'SO(4,4)': (2, 2, -2, -2), "SO(4,4)'": (-2, 2, -2, 2)}; n = (3, 1, 3)
def pot(p, c, a, b, d):                               # V from W by the N = 1 formula; a, b, d = t, u, v
    w = p[0]*a**3+3*p[1]*a*d*d+3*p[2]*a*b*d+p[3]*a**3*b*d**3+c*(p[0]*b*d**3+3*p[1]*a*a*b*d+3*p[2]*a*a*d*d+p[3])
    g = (3*p[0]*a*a+3*p[1]*d*d+3*p[2]*b*d+3*p[3]*a*a*b*d**3+c*(6*p[1]*a*b*d+6*p[2]*a*d*d), 3*p[2]*a*d+p[3]*a**3*d**3+c*(p[0]*d**3+3*p[1]*a*a*d), 6*p[1]*a*d+3*p[2]*a*b+3*p[3]*a**3*b*d*d+c*(3*p[0]*b*d*d+3*p[1]*a*a*b+6*p[2]*a*a*d))
    s = -3*abs(w)**2; y = [z.imag for z in (a, b, d)]
    for i in range(3): s = s+abs(g[i]-n[i]*w/(2j*y[i]))**2*4*y[i]**2/n[i]
    return s/((2*y[0])**3*2*y[1]*(2*y[2])**3)
def hyp(z): return np.array([z.real/z.imag, (abs(z)**2-1)/2/z.imag, (abs(z)**2+1)/2/z.imag])
def point(q, line):                                   # q = (Re t, log Im t, r, s); v and u on the line at distance r, s from i
    t = q[..., 0]+1j*np.exp(q[..., 1]); r, s = q[..., 2], q[..., 3]
    return (t, 1j*np.exp(s), 1j*np.exp(r)) if line == 0 else (t, np.tanh(s)+1j/np.cosh(s), np.tanh(r)+1j/np.cosh(r))
back = lambda a, b: (a+1j)/(np.sqrt(1+a*a+b*b)-b); ST = [(-2, 1/12), (-1, -8/12), (1, 8/12), (2, -1/12)]
def masses(p, c, tuv):                                # gradient and eigenvalues of the 6 x 6 matrix in canonically normalised directions
    q0 = np.concatenate([hyp(w)[:2] for w in tuv]); h = 1e-3*(1+abs(q0)); E = np.eye(6); H = np.zeros((6, 6)); R = np.zeros((6, 6)); F = lambda q: pot(p, c, *[back(q[..., 2*i], q[..., 2*i+1]) for i in range(3)])
    g = np.array([sum(w*F(q0+a*h[i]*E[i]) for a, w in ST)/h[i] for i in range(6)])
    for i in range(6):
        for j in range(i, 6): pts = np.array([q0+a*h[i]*E[i]+b*h[j]*E[j] for a, _ in ST for b, _ in ST]); wt = np.array([x*y for _, x in ST for _, y in ST]); H[i, j] = H[j, i] = wt@F(pts)/h[i]/h[j]
    for b in range(3): w, U = np.linalg.eigh(np.eye(2)+np.outer(q0[2*b:2*b+2], q0[2*b:2*b+2])); R[2*b:2*b+2, 2*b:2*b+2] = U*np.sqrt(w)*np.sqrt(2/n[b])
    return abs(R.T@g).max(), np.linalg.eigvalsh(R.T@H@R)
CS = (0., .1, .3, .4, .41, .5, .7, .775, .8, .85, .9, .97, 1.)
def search(p, c, line, rng):                          # damped Newton steps for the gradient in the four variables, all starts at once
    f = lambda q: pot(p, c, *point(q, line)); q = np.stack([rng.normal(size=NS)*1.5, rng.normal(size=NS)*.8, rng.normal(size=NS)*1.2, rng.normal(size=NS)*1.5], 1); e = 1e-4; E = np.eye(4)
    def gr(q): return np.stack([(8*(f(q+e*d)-f(q-e*d))-(f(q+2*e*d)-f(q-2*e*d)))/(12*e) for d in E], -1)
    lam = np.full(len(q), 1e-2); G = gr(q); n2 = (G**2).sum(1)
    with np.errstate(all='ignore'):
        for _ in range(70):
            J = np.stack([(gr(q+3e-4*d)-gr(q-3e-4*d))/6e-4 for d in E], -1); JT = J.transpose(0, 2, 1); A = J@JT; A = A+((lam*np.trace(A, axis1=1, axis2=2)/4)[:, None, None]+1e-300)*E; A[~np.isfinite(A).all((1, 2))] = E
            st = (JT@np.linalg.solve(A, G[..., None]))[..., 0]; st *= np.minimum(1, 1/(np.abs(st).max(1)+1e-300))[:, None]; st[~np.isfinite(st)] = 0
            q1 = q-st; G1 = gr(q1); m2 = (G1**2).sum(1); good = np.isfinite(m2) & (m2 < n2); q[good] = q1[good]; G[good] = G1[good]; n2[good] = m2[good]; lam = np.where(good, np.maximum(lam/10, 1e-15), np.minimum(lam*5, 1e8))
    val = f(q); return q, val, (np.sqrt(n2) < 1e-7*np.maximum(1, abs(val))) & (val > 1e-5) & (np.abs(q).max(1) < 7)
count, noneg, lost, hits, want = {}, 0, 0, 0, 0
for name, p in P.items():
    rng = np.random.default_rng(SEED); count[name] = 0
    for c in CS:
        found = []                                    # up to the reflections a point is given by V, |T1|, |T2| at this c
        for line in (0, 1):
            q, val, ok = search(p, c, line, rng); here = 0
            for k in np.where(ok)[0]:
                z = point(q[k], line); T = hyp(z[0]); key = np.array([val[k], abs(T[0]), abs(T[1])]); here += name.startswith('SO(4,4)') and abs(key-(2*(1+c*c), 0, 0)).max() < 1e-4
                if any(abs(key-f).max() < 1e-3 for f in found): continue
                found.append(key); g, w = masses(p, c, z); noneg += w[0] > -1e-4*val[k]; lost += g > 1e-4*(1+val[k]); x, U = hyp(z[2]), hyp(z[1])
                print('%-9s c %.3f  %s  V %9.5f  m^2/V %s  T %8.4f %8.4f  x %7.4f %7.4f  U %8.4f %8.4f' % (name, c, ('Re v = 0', '|v| = 1 ')[line], val[k], ' '.join('%7.3f' % y for y in w/val[k]), T[0], T[1], x[0], x[1], U[0], U[1]), flush=True)
            if name.startswith('SO(4,4)'): want += 1; hits += here > 0
        count[name] += len(found)
        if name == "SO(4,4)'": want += 1; hits += any(min(f[1], f[2]) < 1e-3 and max(f[1], f[2]) > .1 for f in found)      # family (ii) or (iii)
say('A: every point found has a negative eigenvalue', not noneg and sum(count.values()) > 0, 'different points up to the reflections: %s, together %d, %.0f s' % (count, sum(count.values()), time.time()-T0)); say('A: every point is critical in all six variables', not lost)
say('A control: the known points of SO(4,4) are found', hits == want, '%d of %d' % (hits, want)); w = masses(P['SO(6,2)'], 1., (back(.7, -.4), 1j, 1j))[1]; say('A control: no negative eigenvalue at the exception', w[0] > -1e-6*w[-1], 'lowest/largest %.0e' % (w[0]/w[-1]))
def parts(T1, T2, g, typ, a):                         # g1 = cos g, g2 = sin g; the label a is A (line |v| = 1) or G (line Re v = 0); label 3 = B
    T3 = np.sqrt(1+T1**2+T2**2); g1, g2 = np.cos(g), np.sin(g); Q = T3**3+g2*T2**3+g1*T1**3; vA, vB, vG = -3*g1*T1, -3*g2*T2, 3*T3
    va, zb = (vA, Q-3*T1*T2*(g2*T1+g1*T2)) if a == 'A' else (vG, Q+3*T2*T3*(T2+g2*T3)); return (zb if typ == 'I' else 4*Q-2*(va+vB)-zb), vB-va, va+vB
def red(T1, T2, g, typ, a): z, d, s = parts(T1, T2, g, typ, a); return -(z+d*d/z+2*s)/2
def newton(q, g, typ, a):
    h, e = 1e-20, 1e-5
    def gr(q): return np.stack([red(q[:, 0]+1j*h, q[:, 1]+0j, g, typ, a).imag/h, red(q[:, 0]+0j, q[:, 1]+1j*h, g, typ, a).imag/h], 1)
    jac = lambda q: np.stack([(gr(q+e*E)-gr(q-e*E))/(2*e) for E in np.eye(2)], 2)
    for _ in range(80):
        G, J = gr(q), jac(q); A = J@J.transpose(0, 2, 1)+(1e-13*(J**2).sum((1, 2))+1e-300)[:, None, None]*np.eye(2); st = (J.transpose(0, 2, 1)@np.linalg.solve(A, G[:, :, None]))[:, :, 0]
        q = q-st*np.minimum(1, .3*(1+np.abs(q).max(1))/(np.abs(st).max(1)+1e-300))[:, None]
    return q, np.sqrt((gr(q)**2).sum(1))
rng = np.random.default_rng(5); t1 = t2 = low = 0; fam = {}
for deg in np.r_[0.2, 1, np.arange(3, 90, 3), 44, 46, 89]:
    g = np.radians(deg); c = np.sqrt((1-np.sin(g))/(1+np.sin(g)))
    for a in 'AG':
        for typ in ('I', 'II'):
            r = np.sinh(rng.uniform(0, 3.0, 3*NS)); al = rng.uniform(0, 2*np.pi, 3*NS)
            with np.errstate(all='ignore'): q, f = newton(np.stack([r*np.cos(al), r*np.sin(al)], 1), g, typ, a)
            seen = set()
            for k in np.where(np.isfinite(f) & (f < 1e-9) & (np.abs(q).max(1) < 200))[0]:
                z, d, s = parts(*q[k], g, typ, a); v = red(*q[k], g, typ, a); key = (round(q[k, 0], 3), round(q[k, 1], 3))
                if key in seen or not d/z > 1+1e-9: low += key not in seen; seen.add(key); continue
                seen.add(key); t1 += typ == 'I'
                if typ == 'II' and v > 1e-9: t2 += 1; fam[round(float(c), 4)] = fam.get(round(float(c), 4), 0)+1; print('SO(6,2) type II, %s: c %.4f  T %8.4f %8.4f  V/(1+c^2) %.4f  beta %.4f' % ('|v| = 1' if a == 'A' else 'Re v = 0', c, *q[k], v, d/z))
say('B: SO(6,2): type I with beta > 1 never found', t1 == 0, '%d solutions with beta <= 1' % low); say('B: SO(6,2): type II with V > 0, one point for each c', t2 > 0 and set(fam.values()) == {1}, 'c = %s' % sorted(fam))
print('RESULT lines_search %s, %.0f s' % ('OPEN: %s' % bad if bad else 'PASSED', time.time()-T0)); sys.exit(bool(bad))
