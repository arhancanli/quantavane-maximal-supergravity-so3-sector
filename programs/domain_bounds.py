#!/usr/bin/env python3
"""The constants of Section 7 (domain of the computation), and random tests of the inequalities behind them.
Part 1: every number is rational; square roots are rounded up or down, so the printed bounds are true bounds. Part 2: floating-point tests at random points
that satisfy equation (E) of the paper, with rho >= 0 (not a proof; a wrong inequality would show). Standard library only. RESULT ... PASSED or OPEN; exit code 1 if anything is open."""
import cmath, math, random, sys
from fractions import Fraction as Q
S = 10**12; bad = []
def up(x): x = Q(x); return Q(math.isqrt(math.ceil(x*S*S))+1, S) if x > 0 else Q(0)
def dn(x): x = Q(x); return Q(math.isqrt(math.floor(x*S*S)), S) if x > 0 else Q(0)
def say(n, ok, t=''): print('RESULT %-72s %s %s' % (n, 'PASSED' if ok else 'OPEN', t)); ok or bad.append(n)
f = lambda x: '%.3f' % float(x)
# ---- T^2+m^2 = N >= 4 and T^2+m^2-1 >= 6 sqrt(|theta|^2+j^2) >= 6 T |m|, so x = |m|/T satisfies 1+x^2 > 6 x: x^2 < r = 17-12 sqrt 2
r = 17-12*dn(2); a2 = (1+r)/4; say('m^2/T^2 <= 0.02944, 1/T^2 <= 0.2574, 1/T <= 0.5074', r <= Q('0.02944')+Q(1, 10**5) and a2 <= Q('0.2574') and up(a2) <= Q('0.5074'))
A2 = Q('0.2574'); G2 = Q('1.02945')                   # n1/T^2 = 1+m^2/T^2-1/T^2 <= G2-a^2
# ---- Lemma 16: u = q(y-1)/n1^2.   (N2): 3u sqrt(y)/(sqrt(y)+1) <= 1+1.5k+(1+a0)(2+2 sqrt(1.5(u+Psi)+x))
def kap(y0):                                          # sup over l of min(4.5 l/y0, 1/(8 l)) (2+12 l)
    l = up(y0/36); return Q(9, 2)*l/y0*(2+12*l)
def compact(u, y0):                                   # difference right - left of (N2) at u, and its parts
    sy = dn(y0); c = y0/(y0-1)*u/(u-1); C0 = 12; assert 9+kap(y0) <= C0; b = 2-9*c; w = (u+C0*c)/6      # Psi <= c (12+54 l), 12 l^2+2l <= (u+Psi)/6
    l = (-b+up(b*b+48*w))/24; Psi = c*(C0+54*l); k = 4+(Q(3, 4)*up(y0)+Q(3, 2)*y0)/(Q(3, 2)*(y0-Q(1, 4)))+12*l; a0 = 1/(2*sy)
    return 1+Q(3, 2)*k+(1+a0)*(2+2*up(Q(3, 2)*(u+Psi)+Q('4.1')))-3*u*sy/(sy+1), l, Psi
def split(u, y0, q0):
    sy = dn(y0); c = y0/(y0-1)*u/(u-1); l = up(((1+1/Q(q0))/4 if q0 < 3 else Q(1, 3))*u*y0/(y0-1)); k = 8; Psi = c*k*(Q(15, 2)+18*l+min(Q(9, 2)*l/y0, 1/(8*l))); a0 = 1/(2*sy)
    return 1+Q(3, 2)*k+(1+a0)*(2+2*up(Q(3, 2)*(u+Psi)+Q(3, 4)))-3*u*sy/(sy+1), l, Psi
y1 = Q('3.88'); y2 = Q('15.05')
say('T^2 >= 3.88, T^4 >= 15.05', 1/A2 >= y1 and 1/A2**2 >= y2)
d, l, Psi = compact(Q(41), y1); say('e = +1, y >= 3.88: u <= 41', d < 0, 'l %s, Psi %s, right-left %s' % (f(l), f(Psi), f(d)))
d, l, Psi = compact(Q('26.2'), y2); say('e = +1, y >= 15.05: u <= 26.2', d < 0, 'right-left %s' % f(d))
d, l, Psi = split(Q(65), y1, 3); say('e = -1, y >= 3.88, q >= 3: u <= 65', d < 0, 'l %s, Psi %s, right-left %s' % (f(l), f(Psi), f(d)))
g2 = G2*G2; yy = y2/(y2-1); LIM = (31, [(3, 44), (1, 48), ('0.3', 57), ('0.1', 73), ('0.03', 100), ('0.01', 137), ('0.003', 197), ('0.001', 279), ('0.00036', 400)])
say('charts 11 to 13, e = +1: q z_i^2/T^4 <= 31', Q('26.2')*yy*g2 <= LIM[0], f(Q('26.2')*yy*g2)); QHS = []
for q0, lim in LIM[1]:
    U = Q(lim)/(yy*g2); d = split(U, y2, Q(q0))[0]; QHS.append((Q(q0), Q(lim), U)); say('charts 11 to 13, e = -1, q >= %s: q z_i^2/T^4 <= %d' % (q0, lim), d < 0, 'u <= %s, right-left %s' % (f(U), f(d)))
# ---- ranges of the variables of the charts
h = 65*y1/(y1-1)*g2; say('charts 5 to 10: q z_i^2/T^4 <= 95, |x| <= 5, |mu| <= 2.5', h <= 95 and up((h+1)/4) <= 5 and up((h+1)/16) <= Q('2.5'), f(h))
yM = (Q('2.35')**2/r*dn(1)**2); h = 65*yM/(yM-1)*g2+A2; say('charts 14 to 19: lambda <= 2.35', up(h/16) <= Q('2.35'), f(up(h/16)))
def branch(q1):                                       # largest S3 <= 0.72 with 2 S3 sqrt(1-S3^2) <= 3.05 sqrt(q), q <= q1; divided by sqrt(q)
    E = Q('3.05')*up(q1); return None if E >= Q('0.998') else (1-dn(1-E*E))/2
def cdB(QU, QL, q0, q1):                              # bounds for S3/y_B, |mu|, delta on q0 <= q <= q1; QU: bound of q/y_B^2 without the factor (n1/T^2)^2
    s2 = branch(q1); sq_ = Q('0.72')/dn(q0) if s2 is None else min(up(s2)/dn(q1) if q1 > 0 else Q('1.53'), Q('0.72')/dn(q0) if q0 > 0 else Q(99)); sq_ = max(sq_, Q('1.525')); mx = lo = 0; n = 60
    for i in range(n):                                # a in [a_i, a_{i+1}]
        a, b = [Q('0.5074')*Q(k, n) for k in (i, i+1)]; w = QU*(G2-a*a)**2; mu2 = w*Q(2, 27); X = b*sq_*w*Q('0.2722')         # mu^2 = j^2/y^2 <= (q/y^2) N(N+2)/(4(2N+1)^2), N >= 4
        den = 2*(1-r); mx = max(mx, (b*b*(8*mu2+w)+4*b**4*mu2)/den+X); lo = min(lo, -(b*b*8*mu2+6*b**4*mu2)/den-X)
    return sq_*up(QU*g2), up(QU*g2/16), mx, lo
def B_(pieces): z = [cdB(*p) for p in pieces]; return max(x[0] for x in z), max(x[1] for x in z), max(x[2] for x in z), min(x[3] for x in z)
c = Q('26.2')*yy; grid = [Q(k, 1000) for k in (0, 1, 5, 20, 50, 80, 95, 107)]; pc = [(c, 0, p, q) for p, q in zip(grid, grid[1:])]+[(c, 0, Q('0.107'), Q(99))]
s, m, x, l = B_(pc); say('charts 11 to 13, e = +1: S3/y <= 12.96, |mu| <= 2, -13 <= de <= 25', s <= Q('12.96') and m <= 2 and x <= 25 and l >= -13, 'S3/y %s, mu %s, de %s .. %s' % tuple(map(f, (s, m, l, x))))
ps = []; qs = [q for q, _, _ in QHS]; hi = [Q(99)]+qs[:-1]
for (q0, lim, U), q1 in zip(QHS, hi):
    if q0 == Q('0.00036'): U = Q(346)
    cut = sorted({q0, q1}|{z for z in grid if q0 < z < q1}); ps += [(U*yy, 0, p, q) for p, q in zip(cut, cut[1:])]
U4 = Q(346); say('charts 11 to 13, e = -1, q >= 0.00036: u <= 346', split(U4, y2, Q('0.00036'))[0] < 0); ps.append((U4*yy, 0, Q(0), Q('0.00036'))); s, m, x, l = B_(ps); say('charts 11 to 13, e = -1: S3/y <= 33.06, |mu| <= 5, -82 <= de <= 164', s <= Q('33.06') and m <= 5 and x <= 164 and l >= -82, 'S3/y %s, mu %s, de %s .. %s' % tuple(map(f, (s, m, l, x))))
# ---- part 2: random points
rnd = random.Random(7); W = cmath.exp(2j*math.pi/3); worst = {}; cnt = 0; neg = 0
def note(k, v): worst[k] = max(worst.get(k, -9e99), v)
while cnt < 20000:
    T = 2*math.exp(rnd.expovariate(1.2)); m = rnd.choice([1, -1])*T*rnd.uniform(0, .1716)*rnd.random()**rnd.choice([1, 4]); ph = rnd.uniform(0, 2*math.pi); 
    if rnd.random() < .5: ph = math.acos(max(-1, min(1, rnd.choice([1, -1])*(.5+rnd.gauss(0, .1))/T)))*rnd.choice([1, -1])
    kind = rnd.random()
    if kind < .2: T = rnd.uniform(.5, 2); m = rnd.uniform(-T, T); ph = rnd.uniform(0, 6.3)
    elif kind < .6: T = 2+rnd.expovariate(.5); m = rnd.gauss(0, 3e-3)/T; ph = math.acos(rnd.choice([1, -1])*(.5+rnd.random()*1e-4)/T)*rnd.choice([1, -1])
    c, s_ = math.cos(ph), math.sin(ph); al, be = c*T, m*s_; nn = al*al+be*be; ga = (8*T*T*m*m+4*nn-T*T-m*m-1)/(2*(T*T-m*m))
    if nn < ga*ga: continue
    dd = rnd.choice([1, -1])*math.sqrt(nn-ga*ga); e = (complex((al*ga-be*dd)/nn, (be*ga+al*dd)/nn))**(1/3); th = e*complex(c*T, -m*s_); xi = e*complex(-c*m, s_*T); N = abs(th)**2+abs(xi)**2; j = (th*xi.conjugate()).real; Qq = abs(th)**2+j*j; q = 16*j*j+4*abs(th)**2-1; rho = (N-1)**2-36*Qq
    if rho < 0: neg += N < 4; continue
    cnt += 1; g = xi*xi-th*th; G = abs(g); Th = th*e*e; E = e**6; t3 = (th**3).real; dq = (4*N+2)*q+(64*N+32)*j*j-2-16*t3
    note('N >= 4', 4-N); note('q >= 0', -q); note('q\' >= 0 (Lemma 15)', -dq/(1+N*q)); note('(Im Theta)^2 <= (N+2) q/(4N)', (Th.imag)**2-(N+2)*q/4/N-1e-12*N*N)
    if q < .107: note('|Im E| <= 3.05 sqrt q', abs(E.imag)-3.05*math.sqrt(max(q, 0))-1e-7)
    if q < 3.6e-4:
        A = abs(th)**2; dN = 6*N*N+8*N+2-24*Qq+8*A; dg = 6*(N+1)*g+4*N*th.conjugate()+8*th*th; dt = 2*N*th-2*th.conjugate()**2; gc = g.conjugate(); ds = 2*(N+1-2*A)
        dmu = 2*gc*dg.conjugate()-4*dt*gc-4*th*dg.conjugate()-64*th*dt-12*dN*th.conjugate()-12*N*dt.conjugate()+6*ds*g+6*dg; dr = 2*(N-1)*(dN-ds)-36*(4*N*A-4*t3+(8*N+4)*j*j)
        note('|mu\' e^4 - rho\'| <= 150 N^2 sqrt q', abs(dmu*e**4-dr)/N/N-150*math.sqrt(max(q, 0))-1e-6); note('rho\' >= 33 N^2', 33-dr/N/N)
# ---- the identities behind Lemma 16, at solutions, and the derivatives of rho, mu, q, h along the flow, by differences
def units(b):
    M = [1, W, W*W]; th = sum(M[i]*b[i].real for i in range(3))/3; xi = 1j*sum(M[i]*b[i].imag for i in range(3))/3; N = abs(th)**2+abs(xi)**2; j = (th*xi.conjugate()).real; g = xi*xi-th*th; gc = g.conjugate(); tc = th.conjugate()
    return th, xi, N, j, g, 16*j*j+4*abs(th)**2-1, (N-1)**2-36*(abs(th)**2+j*j), gc*gc-4*th*gc-32*th*th-12*N*tc+6*g
def det3(M): return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
done = tries = 0
while done < 300 and tries < 20000:
    tries += 1; T = 2.1+rnd.expovariate(1); m = rnd.gauss(0, .15)*T; ph = rnd.uniform(0, 2*math.pi); c, s_ = math.cos(ph), math.sin(ph); al, be = c*T, m*s_; nn = al*al+be*be; ga = (8*T*T*m*m+4*nn-T*T-m*m-1)/(2*(T*T-m*m))
    if nn < ga*ga: continue
    dd = math.sqrt(nn-ga*ga); e = complex((al*ga-be*dd)/nn, (be*ga+al*dd)/nn)**(1/3); th = e*complex(c*T, -m*s_); xi = e*complex(-c*m, s_*T); b = [complex(2*((W**(-i))*th).real, 2*((W**(-i))*xi).imag) for i in range(3)]
    A = [(z+1)*(z-2)/(z+1).conjugate() for z in b]; ep = (th+xi)*(th-xi).conjugate()-1; ze = complex(rnd.gauss(0, 2), rnd.gauss(0, 2)); val = []; note('sum A = 0', abs(sum(A))/(1+max(map(abs, A)))-1e-9); d0 = 1e-6/(1+abs(ep))
    for d in (d0, -d0):
        b1 = [z+d*(2*ep*z.conjugate()+ep.conjugate()*a) for z, a in zip(b, A)]; s1 = 1-d*ep; z1 = units([z/s1 for z in b1]); k = abs(s1)**2; val.append((k*k*z1[6], k*k*z1[7], k*k*z1[5], k*(2*(z1[2]-1)-12*(z1[0]*ze).real)))
    dv = [(p-r_)/2/d0 for p, r_ in zip(*val)]; th, xi, N, j, g, q, rho, mu = units(b); A2 = abs(th)**2; Qq = A2+j*j; t3 = (th**3).real; tc = th.conjugate(); gc = g.conjugate(); n1 = N-1
    dN = 6*N*N+8*N+2-24*Qq+8*A2; dg = 6*(N+1)*g+4*N*tc+8*th*th; dt = 2*N*th-2*tc*tc; ds = 2*(N+1-2*A2); dgc = dg.conjugate()
    F_ = [2*n1*(6*N*N+6*N-24*Qq+12*A2)-144*N*A2+144*t3-(288*N+144)*j*j, 2*gc*dgc-4*dt*gc-4*th*dgc-64*th*dt-12*dN*tc-12*N*dt.conjugate()+6*ds*g+6*dg, (4*N+2)*q+(64*N+32)*j*j-2-16*t3, 12*(N*(N+1)-4*Qq-2*N*(th*ze).real+2*A2+2*(tc*tc*ze).real)]
    for n_, x, y in zip(("rho'", "mu'", "q'", "h'"), dv, F_): note('formula for '+n_, abs(x-y)/(1+N)**3/(1+abs(ze))-1e-5)
    X = [rnd.gauss(0, 1.5), rnd.gauss(0, 1.5), rnd.gauss(0, 10)]                              # Newton: zeta and kappa from the two equations (G0)
    def eqs(X): z = complex(X[0], X[1]); K = X[2]; z2 = z*z; u = 3*q*z2+2*rho*z.conjugate()+2*mu*z-mu.conjugate()-9*K*th; return [u.real, u.imag, q*((z2*z).real-1)+rho*(abs(z2)-1)+(mu*(z2-z.conjugate())).real-3/8*K*(K-2*(2*n1-12*(th*z).real))]
    for _ in range(60):
        f0 = eqs(X); J_ = [[(p-r_)/2e-6 for p, r_ in zip(eqs([x+1e-6*(i == k) for i, x in enumerate(X)]), eqs([x-1e-6*(i == k) for i, x in enumerate(X)]))] for k in range(3)]; M3 = [[J_[k][i] for k in range(3)] for i in range(3)]; D0 = det3(M3)
        if D0 == 0 or max(map(abs, X)) > 1e4: break
        X = [X[k]-det3([[f0[i] if l == k else M3[i][l] for l in range(3)] for i in range(3)])/D0 for k in range(3)]
    if not max(map(abs, X)) < 1e3 or not max(map(abs, eqs(X))) < 1e-7*(1+N)**2: continue
    z = complex(X[0], X[1]); K = X[2]; r_ = abs(z)**2
    if r_ < 1e-2: continue
    done += 1; L = (th*z).real; Pi = 1-3*r_+2*(z**3).real; S_ = K-(2*n1-12*L); sc = (1+N)**2*(1+r_)**2*(1+abs(K)); note('identity (Cc)', abs(K*(1.5*(r_-.25)*(S_-2*n1)+4.5*L+9*(tc*z*z).real)-Pi*(rho-q*(r_-1)))/sc-1e-7)
    WW = 3*q*z**3+mu.conjugate()*z+9*K*th*z; note('identity for M', abs(1.5*q*(r_-1+Pi)+9*K*L-(WW.real+rho*(z**3).real/r_-(WW.conjugate()*z**3).real/2/r_**2))/sc-1e-7)
say('300 solutions for the identities', done == 300, '%d tries' % tries)
for k, v in worst.items(): say('random test of '+k, v < 1e-7, 'largest excess %.1e' % v)
say('control: points with rho < 0 and N < 4 exist', neg > 20, str(neg))
print('%s: domain_bounds.py' % ('OPEN: '+', '.join(bad) if bad else 'ALL PASSED')); sys.exit(bool(bad))
