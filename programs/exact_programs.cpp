// Exact check, modulo a random prime of 61 bits: what the two interval programs evaluate is what the paper defines.
// The sources first/programs/cover.cpp and second/programs/boxes.cpp (with its lists terms*.txt) are included UNCHANGED; their formulas are evaluated with a number type
// for the field with p elements in place of intervals, and compared with the three-label form of the paper (Theorem 5 and Lemma 6), computed here from A_a, b_a.
// Points: all solutions of N = 8 (T, m, the angle and z are free; e^3 = C3 + i S3 is found from N = 8), every chart, every sign, both families |z_r| <= 512 and >= 512.
// An identity that is false could pass by accident with probability <= 100*12*deg/p + 48*height/(60*1.1e15) at one point (see README); deg and height are
// bounded by running the same code with the type Bd. The doubles 2./9 and 2./27 in cover.cpp are read as the fractions 2/9 and 2/27.
// The second program has two versions of its lists: second/ (passes 1 and 2) and second_pass_3/ (pass 3 of family 0; other lists in chart 8). Compile with -DSECOND=... for the other one.
// usage: exact_programs FOLDER_OF_THE_LISTS [SEED]      lines RESULT ... PASSED or OPEN; exit code 1 if anything is open.
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
#ifndef FIRST
#define FIRST "first/programs/cover.cpp"
#endif
#ifndef SECOND
#define SECOND "second/programs/boxes.cpp"
#endif
#define main main_of_the_first_program
namespace first {
#include FIRST
}
#undef main
#define main main_of_the_second_program
namespace second {
#include SECOND
}
#undef main
// ------------------------------------------------------------------------------------------------ the field
typedef uint64_t u64; typedef unsigned __int128 u128; static u64 PR,IU,W3; static bool FAIL=false; static int ROOTS=0,BITS=0;
static u64 pw_(u64 a,u64 n){ u64 r=1; for(a%=PR;n;n>>=1){ if(n&1) r=(u128)r*a%PR; a=(u128)a*a%PR; } return r; }
struct Fp{ u64 v; Fp():v(0){} Fp(double d); };
static Fp mk(u64 v){ Fp r; r.v=v%PR; return r; }
static inline Fp operator+(Fp a,Fp b){ u64 s=a.v+b.v; Fp r; r.v=s>=PR?s-PR:s; return r; } static inline Fp operator-(Fp a){ Fp r; r.v=a.v?PR-a.v:0; return r; } static inline Fp operator-(Fp a,Fp b){ return a+(-b); }
static inline Fp operator*(Fp a,Fp b){ Fp r; r.v=(u128)a.v*b.v%PR; return r; }
static Fp inv(Fp a){ if(!a.v) FAIL=true; return mk(pw_(a.v,PR-2)); } static inline Fp sq(Fp a){ return a*a; }
Fp::Fp(double d){ if(d==2./9){ v=(mk(2)*inv(mk(9))).v; return; } if(d==2./27){ v=(mk(2)*inv(mk(27))).v; return; } bool neg=d<0; d=std::fabs(d); int k=0; while(d!=std::floor(d)&&k<12){ d*=2; k++; } if(d!=std::floor(d)||d>9e15){ printf("a constant is not a simple fraction\n"); exit(2); }
  Fp r=mk((u64)d); while(k--) r=r*mk((PR+1)/2); v=neg&&r.v?PR-r.v:r.v; }
static bool root(Fp a,Fp&r){ r=mk(pw_(a.v,(PR+3)/8)); if((r*r).v==a.v) return true; r=r*mk(pw_(2,(PR-1)/4)); return (r*r).v==a.v; }     // p = 5 mod 8
static Fp isq(Fp a){ Fp r; if(!root(a,r)) FAIL=true; if((BITS>>ROOTS++)&1) r=-r; return r; }                                  // the sign of a root is chosen by the caller
static bool cube(Fp a,Fp&r){ r=mk(pw_(a.v,(2*(u128)PR+1)/9)); return (r*r*r).v==a.v; }                                          // p = 4 mod 9
static inline Fp operator*(double c,Fp b){ return Fp(c)*b; } static inline Fp operator+(Fp a,double c){ return a+Fp(c); } static inline Fp operator+(double c,Fp a){ return a+Fp(c); } static inline Fp operator-(Fp a,double c){ return a-Fp(c); } static inline Fp operator-(double c,Fp a){ return Fp(c)-a; }
static inline Fp operator/(Fp a,Fp b){ return a*inv(b); }
// ------------------------------------------------------------------------------------------------ bounds: numerator (degree, log2 of the sum of |coefficients|), denominator the same
struct Bd{ double n,d,a,b; Bd():n(0),d(0),a(0),b(0){} Bd(double c):n(0),d(0),a(c==0?0:std::max(0.,std::log2(std::fabs(c)))+6),b(6){ if(c==std::floor(c)){ a=std::max(0.,a-6); b=0; } } Bd(double n,double d,double a,double b):n(n),d(d),a(a),b(b){} };
static Bd operator+(Bd x,Bd y){ if(x.d==0&&y.d==0&&x.b==0&&y.b==0) return Bd(std::max(x.n,y.n),0,std::max(x.a,y.a)+1,0); return Bd(std::max(x.n+y.d,y.n+x.d),x.d+y.d,std::max(x.a+y.b,y.a+x.b)+1,x.b+y.b); }
static Bd operator-(Bd x){ return x; } static Bd operator-(Bd x,Bd y){ return x+y; } static Bd operator*(Bd x,Bd y){ return Bd(x.n+y.n,x.d+y.d,x.a+y.a,x.b+y.b); } static Bd inv(Bd x){ return Bd(x.d,x.n,x.b,x.a); } static Bd operator/(Bd x,Bd y){ return x*inv(y); } static Bd sq(Bd x){ return x*x; }
static Bd isq(Bd x){ return Bd(std::ceil((x.n+x.d)/2),x.d,(x.a+x.b)/2+1,x.b); }                                                 // sqrt(P/Q) = sqrt(PQ)/Q
static Bd operator*(double c,Bd b){ return Bd(c)*b; } static Bd operator+(Bd a,double c){ return a+Bd(c); } static Bd operator+(double c,Bd a){ return a+Bd(c); } static Bd operator-(Bd a,double c){ return a+Bd(c); } static Bd operator-(double c,Bd a){ return a+Bd(c); }
namespace first { template<class X> static S<X> rtc(const S<X>&u){ return isq(1.-sq(u)); } }
// ------------------------------------------------------------------------------------------------ comparison
static double MAXDEG=0,MAXH=0; static long NEQ=0; static std::map<std::string,long> WRONG; static std::string WHERE;
static bool eq(const char*n,Fp a,Fp b){ NEQ++; if(a.v==b.v) return true; WRONG[WHERE+n]++; return false; }
static bool eq(const char*,Bd a,Bd b){ Bd q=a+b; MAXDEG=std::max(MAXDEG,q.n); MAXH=std::max(MAXH,q.a); return true; }
// ------------------------------------------------------------------------------------------------ polynomials of degree <= 3 in (z_r, z_i)
template<class X> struct Po{ X c[4][4]; bool u[4][4]; Po(){ for(auto&r:u) for(auto&q:r) q=false; } explicit Po(X x):Po(){ c[0][0]=x; u[0][0]=true; }
  void add(int i,int j,X x){ if(i+j>3){ printf("degree\n"); exit(2); } c[i][j]=u[i][j]?c[i][j]+x:x; u[i][j]=true; } X get(int i,int j)const{ return u[i][j]?c[i][j]:X(0.); }
  X at(X r,X i)const{ X s(0.); X pr[4]={X(1.),r,r*r,r*r*r},pi[4]={X(1.),i,i*i,i*i*i}; for(int a=0;a<4;a++) for(int b=0;b<4;b++) if(u[a][b]) s=s+c[a][b]*pr[a]*pi[b]; return s; }
  Po part(int k)const{ Po r; for(int a=0;a<4;a++) for(int b=0;b<4;b++) if(u[a][b]&&a+b==k) r.add(a,b,c[a][b]); return r; }
  Po dr()const{ Po r; for(int a=1;a<4;a++) for(int b=0;b<4;b++) if(u[a][b]) r.add(a-1,b,double(a)*c[a][b]); return r; } Po di()const{ Po r; for(int a=0;a<4;a++) for(int b=1;b<4;b++) if(u[a][b]) r.add(a,b-1,double(b)*c[a][b]); return r; } };
template<class X> Po<X> operator+(const Po<X>&a,const Po<X>&b){ Po<X> r=a; for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(b.u[i][j]) r.add(i,j,b.c[i][j]); return r; }
template<class X> Po<X> operator*(const Po<X>&a,const Po<X>&b){ Po<X> r; for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(a.u[i][j]) for(int k=0;k<4;k++) for(int l=0;l<4;l++) if(b.u[k][l]) r.add(i+k,j+l,a.c[i][j]*b.c[k][l]); return r; }
template<class X> Po<X> operator*(double k,const Po<X>&a){ return Po<X>(X(k))*a; }
// ------------------------------------------------------------------------------------------------ the definition (three-label form)
template<class X> struct Cx{ X z,c; }; template<class X> Cx<X> operator*(Cx<X> a,Cx<X> b){ return {a.z*b.z,a.c*b.c}; } template<class X> Cx<X> operator+(Cx<X> a,Cx<X> b){ return {a.z+b.z,a.c+b.c}; } template<class X> Cx<X> operator-(Cx<X> a,Cx<X> b){ return {a.z-b.z,a.c-b.c}; }
template<class X> Cx<X> cj(Cx<X> a){ return {a.c,a.z}; } template<class X> X re(Cx<X> a){ return .5*(a.z+a.c); }
template<class X> struct Pt{ X T,m,c,s,C3,S3,e,I,W,zr,zi; };
static int CHANGE=0;                                                                                                       // control: one constant of the definition changed
template<class X> struct Ref{ Po<X> D,dD,h,dh; X p0,dp0,N,Q,q,dq,rho,c6; Pt<X> P;
  Ref(const Pt<X>&P):P(P){ X one(1.),eb=inv(P.e),I=P.I; Cx<X> e{P.e,eb},th=e*Cx<X>{P.c*P.T-I*P.m*P.s,P.c*P.T+I*P.m*P.s},xi=e*Cx<X>{I*P.s*P.T-P.c*P.m,-(I*P.s*P.T)-P.c*P.m},O{one,one};
    Cx<X> w{P.W,P.W*P.W},M[3]={O,w,w*w},A[3],b[3],dA[3],db[3],g[3]; Cx<X> ep=(th+xi)*cj(th-xi)-O; X p(0.),dp(0.),sb(0.),dsb(0.),v[3],dv[3],n[3],dn[3],Z[3],dZ[3],H[3],dH[3];
    for(int a=0;a<3;a++){ Cx<X> x=cj(M[a])*th,y=cj(M[a])*xi; X r=x.z+x.c,i=y.z-y.c; b[a]={r+i,r-i}; g[a]=b[a]+O; Cx<X> d=b[a]-Cx<X>{X(2.),X(2.)}; A[a]=g[a]*d*Cx<X>{inv(g[a].c),inv(g[a].z)}; }
    eq("sum A = 0",A[0].z+A[1].z+A[2].z,X(0.)); Cx<X> ec=cj(ep); // flow: dA = 3 eps b, db = 2 eps conj(b) + conj(eps) A, d sig = - eps conj(sig), sig = 1
    for(int a=0;a<3;a++){ Cx<X> t=ep*b[a],y=ep*cj(b[a]); dA[a]={3.*t.z,3.*t.c}; db[a]=y+y+ec*A[a]; p=p+A[a].z*A[a].c; dp=dp+dA[a].z*A[a].c+A[a].z*dA[a].c; sb=sb+b[a].z*b[a].c; dsb=dsb+db[a].z*b[a].c+b[a].z*db[a].c; }
    X six=inv(X(6.)),th3=inv(X(3.)); p0=six*p; dp0=six*dp; double k4=CHANGE==1?5:4,k6=CHANGE==2?7:6;
    for(int a=0;a<3;a++){ v[a]=re(g[a]); dv[a]=re(db[a]-ep)-re(g[a]*ec); n[a]=th3*sb-.5*(b[a].z*b[a].c); dn[a]=th3*dsb-.5*(db[a].z*b[a].c+b[a].z*db[a].c); Z[a]=k4*n[a]+2.*v[a]; dZ[a]=k4*dn[a]+2.*dv[a]; H[a]=2.*p0-k6*v[a]; dH[a]=2.*dp0-k6*dv[a]; }
    Po<X> chi[3]; for(int a=0;a<3;a++){ Cx<X> t=M[a]*e*e; chi[a].add(0,0,th3); chi[a].add(1,0,th3*(t.z+t.c)); chi[a].add(0,1,th3*(I*(t.z-t.c))); }                                    // zeta = e^2 (z_r + i z_i), chi_a = (1+2 Re(m_a zeta))/3
    for(int a=0;a<3;a++){ int B=(a+1)%3,C=(a+2)%3; Po<X> l=Po<X>(H[a])+Po<X>(-Z[C])*chi[B]+Po<X>(-Z[B])*chi[C],dl=Po<X>(dH[a])+Po<X>(-dZ[C])*chi[B]+Po<X>(-dZ[B])*chi[C]; D=D+chi[a]*l*l; dD=dD+2.*(chi[a]*l*dl); h=h+Po<X>(H[a])*chi[a]; dh=dh+Po<X>(dH[a])*chi[a]; }
    X A2=th.z*th.c,j=re(th*cj(xi)),j2=j*j; N=A2+xi.z*xi.c; Q=A2+j2; q=16.*j2+4.*A2-1.; rho=sq(N-1.)-36.*Q; dq=(4.*N+2.)*q+(64.*N+32.)*j2-2.-16.*re(th*th*th); c6=sq(P.C3)-sq(P.S3); eq("p0 = N+2",p0,N+2.); }
  Po<X> re3()const{ Po<X> r; X s6=2.*(P.C3*P.S3); r.add(3,0,c6); r.add(1,2,-3.*c6); r.add(2,1,-3.*s6); r.add(0,3,s6); return r; } };                                                 // Re zeta^3
template<class X> X E0(const Pt<X>&P){ X u=P.c*P.T,w=P.m*P.s; return 8.*sq(P.T*P.m)+4.*(u*u)+4.*(w*w)-sq(P.T)-sq(P.m)-1.-2.*((sq(P.T)-sq(P.m))*(P.C3*u+P.S3*w)); }                       // N = 8: E0 = 0
// ------------------------------------------------------------------------------------------------ the variables of the charts
template<class X> bool chart(int ch,double sC,double s2,const Pt<X>&P,X*v,X&R1,X&R2){ X T=P.T,m=P.m,u=P.c*P.T,s=P.s,C=P.C3,S=P.S3,z=P.zi,a,b,c,d,f; R2=s; R1=(ch<=2||(ch>=5&&ch<=7)||ch==13||ch==15)?S:sC*C;
  if(ch<=4){ d=m; b=z/T; if(ch==0||ch==1||ch==3) a=inv(T); else a=ch==2?sC*C:S; c=ch==0?u*a:ch==1?s:u*C; f=(ch<=1?C:ch==3?S:inv(T))/a; if(ch==1) R2=s2*(u*a); }
  else if(ch<=8){ b=T/z; a=ch==7?sC*C:inv(T*b); d=m/b; c=ch==5?u*a:ch==6?s:u*C; f=ch<=6?C/a:ch==7?inv(T*a*b):S/(a*b*b); if(ch==6) R2=s2*(u*a*b); }
  else if(ch==9){ X l=T/z; a=inv(T*l); f=isq(S/a); b=l/f; d=m/l; c=u*C; }
  else if(ch==10){ b=T/z; a=S; f=inv(T*a*b); d=m/b; c=u*C; }
  else if(ch<=13){ b=T*T/z; if(ch==12){ c=isq(S/b); a=inv(T*c); d=m*T/b; } else { a=inv(T); d=m/(a*b); c=ch==11?S/(b*a*a):sC*C; } f=ch==13?u:(u*C+.5)/(b*b); }
  else if(ch<=17){ a=s2*inv(m); d=u*a*a*C; if(ch==14){ b=inv(T*a*a); c=S/(a*b); f=z*a*b; } else if(ch==15){ b=sC*C; c=d/(a*a*b*T); f=z*a*b*c/d; } else if(ch==16){ b=s; c=S/a; f=z/(a*T); R2=d/(a*a*R1*T); } else { b=S/a; c=inv(T*b*a*a); f=z/(a*T); } }
  else { a=S; b=s2*inv(m*a); d=u*sq(a*b)*C; f=z/(a*b*T); if(ch==18) c=inv(T*sq(a*b)); else { c=s; R2=d/(sq(a*b)*R1*T); } }
  v[0]=a; v[1]=b; v[2]=c; v[3]=d; v[4]=f; return !FAIL; }
// ------------------------------------------------------------------------------------------------ the second program
template<class X> X ipw(X a,int e){ X r(1.); bool ng=e<0; for(int k=std::abs(e);k>0;k--) r=r*a; return ng?inv(r):r; }
template<class X> X evl(const std::vector<second::Term>&T,const X*w){ X s(0.); for(auto&t:T){ X q(t.c); for(int k=0;k<t.n;k++) q=q*ipw(w[t.i[k]],t.e[k]); s=s+q; } return s; }
template<class X> X mon(const int*e,const X*w,int half=1){ X r(1.); for(int i=0;i<second::NP;i++) if(e[i]) r=r*ipw(w[i],e[i]/half); return r; }
template<class X> bool prims(const X*v,X z5,X R1,X R2,X*w){ int ch=second::ch; const int*M1=second::M1[ch],*M2=second::M2[ch]; X A1(1.),A2(1.); for(int i=0;i<5;i++){ if(M1[i]) A1=A1*ipw(v[i],M1[i]); if(M2[i]) A2=A2*ipw(v[i],M2[i]); } bool two=ch==11||ch==12; if(two) A2=(ch==11?v[0]:v[0]*v[2])*(v[1]*v[1]*v[4]-.5); if(M2[6]) A2=A2/R1;
  eq("root 1",A1*A1+R1*R1,X(1.)); eq("root 2",A2*A2+R2*R2,X(1.)); for(int i=0;i<5;i++) w[i]=v[i]; w[5]=z5; w[6]=R1; w[7]=R2; w[8]=w[9]=w[10]=X(0.);
  if(two){ X sg=ch==11?v[2]*v[0]*v[0]:v[2]*v[2],t=v[1]*v[4]; w[9]=(sg*sg-4.*v[4]+4.*(t*t))/(R1*R1); }                      // as in prim() of boxes.cpp, items 9 and 10
  if(ch>=8&&ch<=12){ X a2=sq(ch==8?v[0]*v[1]:ch==11?v[0]:ch==12?v[0]*v[2]:v[0]*v[1]*v[4]),mu2=v[3]*v[3],l2=ch==9?sq(v[1]*v[4]):v[1]*v[1],am=a2*mu2,nu=2.*(am*(1.-A2*A2))+4.*mu2-am; if(ch<=10){ X om=ch<=9?v[0]:v[0]*v[4],x=v[2]*om/R1; nu=nu+2.*(x*x)-.5*(om*om); } else nu=nu+.5*w[9]; w[10]=nu/(1.-a2*(ch>=11?a2*l2:l2)*mu2); }
  return !FAIL; }
template<class X> X listA(int k,const X*w){ using namespace second; X y=evl(fn[k].a,w); if(!fn[k].p.empty()) y=y+w[8]*evl(fn[k].p,w); if(!hasP(k)) return y; int a=PA[k],c=PC[k],e[NP]; for(int i=0;i<NP;i++) e[i]=fn[a].sh[i]+fn[c].sh[i]-fn[k].sh[i]; return y+evl(fn[a].a,w)*evl(fn[c].a,w)*mon(e,w); }
template<class X> void lists(const Ref<X>&R,const X*v,X R1,X R2,int z,double t3){ using namespace second; const Pt<X>&P=R.P; X w[NP],zr=P.zr,zi=P.zi,kz=t3*inv(zr); if(!prims(v,z?kz:zr,R1,R2,w)) return;
  Po<X> Dr=R.D.dr(),Di=R.D.di(),hr=R.h.dr(),hi=R.h.di(),R3=R.re3(); X one(1.),y=zr*zr+zi*zi,r3=R3.at(zr,zi),h=R.h.at(zr,zi),D=R.D.at(zr,zi),K=one; if(z) K=kz; auto V=[&](const Po<X>&p){ return p.at(zr,zi); };
  auto F=[&](int k,X a,bool hasb,X b,int dg,bool sg){ X M=mon(fn[k].sh,w),f(1.),g(1.); if(z){ f=ipw(K,dg); if(hasb) g=ipw(K,dg-1); if(sg&&t3<0){ f=-f; g=-g; } } eq(fname[k],listA(k,w)*M,a*f); if(hasb) eq((std::string(fname[k])+", factor of r").c_str(),evl(fn[k].b,w)*M,b*g*mon(fn[FD].sh,w,2)); else if(!fn[k].b.empty()) eq("second part must be empty",X(1.),X(0.)); };
  X h1=V(hr),h2=V(hi),d3=216.*R.q*R.c6; if(z){ w[8]=d3*zr*inv(mon(fn[RI].sh,w)); }
  X nn=81.*V(R.dD); if(z) nn=nn-216.*(R.dq*(r3-1.));                                                                       // family 3 drops 216 dq (Re zeta^3 - 1) >= 0
  F(FD,81.*D,false,one,2,false); F(FV,9.*(h-4.*R.p0),true,one,1,false); F(GR,81.*V(Dr),true,18.*h1,1,true); F(GI,81.*V(Di),true,18.*h2,2,false); F(RR,81.*V(Dr.dr())-162.*(h1*h1),false,one,0,false); F(II,81.*V(Di.di())-162.*(h2*h2),false,one,0,false); F(FT,nn,true,18.*(V(R.dh)-4.*R.dp0),2,false);
  if(z) F(RI,d3,false,one,0,false); else F(RI,81.*V(Dr.di())-162.*(h1*h2),false,one,0,false); F(PI,1.-3.*y+2.*r3,false,one,3,false); F(QH,R.q*zi*zi*inv(sq(sq(P.T))),false,one,0,false); F(RO,R.rho,false,one,0,false);
  if(z){ Po<X> f=R.D+(-1.)*(R.h*R.h); X lc=4.*R.p0-h-R.h.get(0,0); F(LC,9.*lc,false,one,1,false); F(Y1,81.*(.5*V(f.part(1))+f.get(0,0)-4.*(R.p0*lc)),false,one,1,false); } else F(Y1,y-1.,false,one,0,false);
  if(!z){ int m[NP]; X a=listA(RR,w)*listA(II,w),b=sq(listA(RI,w)),M=mon(fn[RR].sh,w)*mon(fn[II].sh,w); for(int i=0;i<NP;i++){ m[i]=2*fn[RI].sh[i]-fn[RR].sh[i]-fn[II].sh[i]; if(m[i]<0){ a=a*ipw(w[i],-m[i]); M=M*ipw(w[i],m[i]); } else if(m[i]>0) b=b*ipw(w[i],m[i]); } X rr=V(Dr.dr())-2.*(h1*h1),ii=V(Di.di())-2.*(h2*h2),ri=V(Dr.di())-2.*(h1*h2); eq("det N",(a-b)*M,6561.*(rr*ii-ri*ri)); } }
// ------------------------------------------------------------------------------------------------ the first program
template<class X> X tot(const first::S<X>&a){ if(a.z) return X(0.); X r=a.v; for(int i=0;i<first::NB;i++) if(a.p[i]) r=r*ipw(first::Base<X>::b[i],a.p[i]); return r; }
template<class X> void coverF(const Ref<X>&R,const X*v,int bits,int z,double t3,bool&hit){ using namespace first; typedef S<X> Y; const Pt<X>&P=R.P; const int c=first::ch; bool B=c>=11&&c<=13; X zr=P.zr,zi=P.zi,kz=t3*inv(zr); X q[6]; for(int i=0;i<5;i++) q[i]=v[i]; q[5]=z?kz:zr; first::zi=z; first::s3=t3;
  auto V=[&](const Po<X>&p){ return p.at(zr,zi); }; Po<X> Dr=R.D.dr(),Di=R.D.di(),hr=R.h.dr(),hi=R.h.di(); X a=inv(P.T),a2=a*a,a3=a2*a,a4=a2*a2,h=V(R.h),D=V(R.D),h1=V(hr),h2=V(hi),half(.5),nh=9.*half; const bool field=std::is_same<X,Fp>::value; X g=nh*a4;
  for(int e=1;e>=-1;e-=2) for(int k=0;k<2;k++){ first::ee=e; Out<Y> o; Ctx<X> w; OutZ<Y> oz; X r0=k?X(3.):P.m; Y rs(r0); ROOTS=0; BITS=bits; Rx<Y>::p=&rs; F<X>(q,o,w,z?&oz:nullptr); Rx<Y>::p=nullptr;
    X l=B?v[1]*a:tot(w.ell),lam=l*a2,gi=nh*(l*a3); if(B){ lam=a3; gi=nh*(a4/v[1]); }                                        // powers divided out: D l^2 a^4 (charts 11 to 13: a^6)
    if(field){ X C=tot(w.C3),S_=tot(w.S3),cc=tot(w.c),aa=tot(w.a); if(memcmp(&C,&P.C3,sizeof(X))||memcmp(&S_,&P.S3,sizeof(X))||memcmp(&cc,&P.c,sizeof(X))||memcmp(&aa,&a,sizeof(X))) return; X e0=z?tot(oz.e0):tot(o.e0),nul(0.); if(memcmp(&e0,&nul,sizeof(X))) return; hit=true; }
    X n2=9.*(half*half); eq("qh",tot(w.qh),R.q*zi*zi*a4); if(B){ eq("sg",tot(w.sg)*v[1],P.S3); eq("y",tot(w.y),sq(P.T)/zi); } else { eq("lam",tot(w.lam),zi*tot(w.om)*l*l); eq("om",tot(w.om)*l,a); eq("SA",tot(w.SA)*tot(w.om),P.C3*P.S3); }
    if(!z){ X s=r0/lam,es=double(e)*s; eq("D",tot(o.D),lam*lam*D); eq("V",tot(o.V),lam*(s+double(e)*(h-4.*R.p0))); eq("gr",tot(o.gr),g*(V(Dr)+2.*(es*h1))); eq("gi",tot(o.gi),gi*(V(Di)+2.*(es*h2))); eq("rb",tot(o.rb),4.*(a4*R.rho));
      X frr=V(Dr.dr())-2.*(h1*h1),fii=V(Di.di())-2.*(h2*h2),fri=V(Dr.di())-2.*(h1*h2),k1=B?a2/sq(v[1]):a2; eq("nrr",tot(o.nrr),n2*(a4*frr)); eq("nii",tot(o.nii),n2*(k1*fii)); eq("det",tot(o.det),n2*n2*(a4*k1)*(frr*fii-fri*fri)); eq("T",tot(o.T),nh*(lam*lam*a2)*(V(R.dD)+2.*(es*(V(R.dh)-4.*R.dp0)))); }
    else { X Pv=tot(oz.Pc)*zr; Y G,Vv,T,E,Dv,H; ROOTS=0; BITS=k; bool F0=FAIL; eqz<X>(oz,Y(Pv),G,Vv,T,E,Dv,H); if(FAIL){ FAIL=F0; continue; }     // D must be a square here
      X vz=tot(oz.vz),r=tot(Vv)-double(e)*vz,K=lam*kz,es=double(e)*(r/K); eq("D",tot(Dv),K*K*D); eq("r^2 = D",r*r,tot(Dv)); eq("V",vz,K*(h-4.*R.p0)); eq("gr",tot(G),t3*(kz*g)*(V(Dr)+2.*(es*h1))); eq("gi",tot(H),kz*kz*gi*(V(Di)+2.*(es*h2))); eq("rb",tot(oz.rb),4.*(a4*R.rho));
      eq("T without a positive term",tot(T),nh*(K*K*a2)*(V(R.dD)+2.*(es*(V(R.dh)-4.*R.dp0))-(8./1.)*inv(X(3.))*(R.dq*(V(R.re3())-1.)))); X frr=V(Dr.dr())-2.*(h1*h1),fii=V(Di.di())-2.*(h2*h2); eq("lower bound of P",Pv-tot(oz.lo),n2*(a4*frr)); eq("upper bound of P",tot(oz.hi)-Pv,n2*(a4*fii));
      Po<X> f=R.D+(-1.)*(R.h*R.h); X L=h-2.*(R.N-1.); eq("L",-12.*tot(oz.Lz),kz*a2*L); eq("identity (ii)",tot(E),9.*(lam*K)*(.5*V(f.part(1))+f.get(0,0)-4.*(R.p0*(4.*R.p0-h-R.h.get(0,0))))); } } }
// ------------------------------------------------------------------------------------------------
static std::mt19937_64 G; static Fp rnd(){ return mk(2+G()%(PR-3)); }
template<class X> void circle(X t,X&c,X&s){ X d=inv(1.+t*t); c=(1.-t*t)*d; s=2.*t*d; }
template<class X> void solve(Pt<X>&P,X D_,X&al,X&be,X&ga,X&nn){ (void)D_; al=P.c*P.T; be=P.m*P.s; X G_=sq(P.T)-sq(P.m); nn=al*al+be*be; ga=(8.*sq(P.T*P.m)+4.*nn-sq(P.T)-sq(P.m)-1.)*inv(2.*G_); }
static std::vector<std::vector<Pt<Fp>>> POINTS; static long TRIED=0;
static void sample(){ for(;;){ TRIED++; FAIL=false; Pt<Fp> P; P.I=mk(IU); P.W=mk(W3); P.T=rnd(); P.m=rnd(); P.zr=rnd(); P.zi=rnd(); circle(rnd(),P.c,P.s); Fp al,be,ga,nn,d; solve(P,d,al,be,ga,nn); if(FAIL||!root(nn-ga*ga,d)) continue; std::vector<Pt<Fp>> L; bool ok=true;
    for(int k=0;k<2&&ok;k++,d=-d){ P.C3=(al*ga-be*d)*inv(nn); P.S3=(be*ga+al*d)*inv(nn); Fp e,t; if(!cube(P.C3+P.I*P.S3,e)||!root(P.S3*P.zi,t)){ ok=false; break; } for(int j=0;j<3;j++){ P.e=e; L.push_back(P); e=e*P.W; } } if(ok&&!FAIL){ POINTS.push_back(L); return; } } }
static int signs(int c,double S[4][2]){ int n=0; for(double p:{1.,-1.}) for(double q:{1.,-1.}){ bool useC=!(c==0||c==1||c==5||c==6),use2=(c==1||c==6||c>=14); if((p<0&&!useC)||(q<0&&!use2)) continue; S[n][0]=p; S[n][1]=q; n++; } return n; }
template<class X> void both(const Ref<X>&R,int c,double p,double q,int what){ X v[5],R1,R2; FAIL=false; ROOTS=0; for(int b=0;b<((c==9||c==12)?2:1);b++){ ROOTS=0; BITS=b; if(!chart(c,p,q,R.P,v,R1,R2)){ WRONG["no point"]++; return; }
  if(what&2) for(int z=0;z<=3;z+=3) for(double t3:{1.,-1.}){ if(!z&&t3<0) continue; WHERE="second program, chart "+std::to_string(c)+(z?", |z_r| large: ":": "); second::setone(c,p,q,1,z,t3); lists(R,v,R1,R2,z,t3); }
  if(what&1){ first::ch=c; first::sC=p; first::s2=q; for(int z=0;z<=3;z+=3) for(double t3:{1.,-1.}){ if(!z&&t3<0) continue; WHERE="first program, chart "+std::to_string(c)+(z?", |z_r| large: ":": "); bool hit=false; for(int k=0;k<4&&!hit;k++){ FAIL=false; coverF(R,v,k,z,t3,hit); if(std::is_same<X,Bd>::value) hit=true; } if(!hit) WRONG[WHERE+"no choice of signs"]++; FAIL=false; } } } }
static long wrong(){ long n=0; for(auto&x:WRONG) n+=x.second; return n; }
static bool result(const char*n,bool ok,const std::string&x){ printf("RESULT %-58s %s %s\n",n,ok?"PASSED":"OPEN",x.c_str()); int k=0; if(!ok) for(auto&q:WRONG) if(k++<12) printf("    different: %s (%ld)\n",q.first.c_str(),q.second); return ok; }
// the equation N = 8 itself, at points that do not satisfy it
static void equation(int c,double p,double q){ FAIL=false; Pt<Fp> P; P.I=mk(IU); P.W=mk(W3); P.e=mk(1); Fp r; do{ P.T=rnd(); P.m=rnd(); P.zr=rnd(); P.zi=rnd(); circle(rnd(),P.c,P.s); circle(rnd(),P.C3,P.S3); }while(!root(P.S3*P.zi,r)); Fp v[5],R1,R2,w[second::NP]; ROOTS=BITS=0; chart(c,p,q,P,v,R1,R2);
  for(int z=0;z<=3;z+=3) for(double t3:{1.,-1.}){ if(!z&&t3<0) continue; WHERE="equation, chart "+std::to_string(c)+": "; second::setone(c,p,q,1,z,t3); prims(v,z?t3*inv(P.zr):P.zr,R1,R2,w); eq("second program",evl(second::fn[second::E0].a,w)*mon(second::fn[second::E0].sh,w),E0(P));
    first::ch=c; first::sC=p; first::s2=q; first::zi=z; first::s3=t3; first::ee=1; bool hit=false; Fp u[6]; for(int i=0;i<5;i++) u[i]=v[i]; u[5]=z?t3*inv(P.zr):P.zr; typedef first::S<Fp> Y; for(int k=0;k<4&&!hit;k++){ first::Out<Y> o; first::Ctx<Fp> x; first::OutZ<Y> oz; Y rs(mk(5)); ROOTS=0; BITS=k; first::Rx<Y>::p=&rs; first::F<Fp>(u,o,x,z?&oz:nullptr); first::Rx<Y>::p=nullptr; if(tot(x.C3).v!=P.C3.v||tot(x.S3).v!=P.S3.v||tot(x.c).v!=P.c.v) continue; Fp y=(c>=11&&c<=13)?inv(sq(v[1])):mk(1); if((tot(z?oz.e0:o.e0)+E0(P)*y*inv(sq(P.T))).v==0) hit=true; } NEQ++; if(!hit) WRONG[WHERE+"first program"]++; } }
int main(int ac,char**av){ std::string dir=ac>1?av[1]:"second"; u64 seed=ac>2?strtoull(av[2],0,10):20261225; bool quick=ac>3; G.seed(seed); bool ok=true;
  auto prime=[&](u64 n){ PR=n; for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){ u64 d=n-1; int s=0; while(d%2==0){ d/=2; s++; } u64 x=pw_(a,d); if(x==1||x==n-1) continue; bool c=true; for(int i=1;i<s&&c;i++){ x=(u128)x*x%n; if(x==n-1) c=false; } if(c) return false; } return true; };
  u64 n; do{ n=(1ull<<60)+G()%(1ull<<60); n+=13+72-n%72; }while(!prime(n)); PR=n; for(u64 g=2;;g++) if(pw_(g,(PR-1)/2)==PR-1){ IU=pw_(g,(PR-1)/4); break; } for(u64 g=2;;g++) if((W3=pw_(g,(PR-1)/3))!=1) break;
  printf("prime %llu = 13 mod 72 (seed %llu)\n",(unsigned long long)PR,(unsigned long long)seed);
  const char*nm[3]={"/terms.txt","/terms3p.txt","/terms3m.txt"}; for(int k=0;k<3;k++) if(!second::load((dir+nm[k]).c_str(),second::RAW[k],20*(k?second::NF3:second::NF))){ printf("RESULT lists OPEN: %s%s\n",dir.c_str(),nm[k]); return 1; }
  double S[4][2]; const int NPT=quick?1:3; for(int i=0;i<NPT;i++) sample(); printf("%d points, each with all 6 values of e (two solutions of N = 8, three cube roots); %ld tries\n",NPT,TRIED);
  { Pt<Bd> P; Bd x(1,0,0,0); P.T=P.m=P.zr=P.zi=x; P.I=P.W=Bd(1.); circle(x,P.c,P.s); Bd al,be,ga,nn; solve(P,x,al,be,ga,nn); Bd d=isq(nn-ga*ga); P.C3=(al*ga-be*d)*inv(nn); P.S3=(be*ga+al*d)*inv(nn); Bd e3=P.C3+P.I*P.S3; P.e=Bd(std::ceil((e3.n+2*e3.d)/3),e3.d,(e3.a+2*e3.b)/3+1,e3.b); Ref<Bd> R(P); for(int c=0;c<20;c++){ int m=signs(c,S); (void)m; both(R,c,S[0][0],S[0][1],3); }
    printf("bounds from the same formulas: degree <= %.2e, height <= %.2e bits; accident at one point <= %.0e (degree) + %.0e (prime)\n",MAXDEG,MAXH,1200*MAXDEG/double(PR),48*MAXH/60/1.1e15); }
  WRONG.clear(); for(int i=0;i<2*NPT;i++) for(int c=0;c<20;c++){ int m=signs(c,S); for(int k=0;k<m;k++) equation(c,S[k][0],S[k][1]); } ok&=result("equation N = 8, both programs, 20 charts",!wrong(),std::to_string(NEQ)+" comparisons");
  for(int what:{2,1}){ WRONG.clear(); NEQ=0; for(auto&L:POINTS) for(auto&P:L){ Ref<Fp> R(P); for(int c=0;c<20;c++){ int m=signs(c,S); for(int k=0;k<m;k++) both(R,c,S[k][0],S[k][1],what); } } ok&=result(what==2?"second program (boxes.cpp, lists) = three-label form":"first program (cover.cpp) = three-label form",!wrong(),std::to_string(NEQ)+" comparisons"); }
  if(!quick){ Pt<Fp> P=POINTS[0][0]; Ref<Fp> R(P); long all=0,hit=0,idle=0; std::string miss;                                    // every list: one coefficient changed by one unit
    for(int f=0;f<3;f++) for(auto&r:second::RAW[f]){ if(r.c.empty()) continue; if(f&&r.n=="dq"){ idle++; continue; } size_t t=G()%r.c.size(); double old=r.c[t]; r.c[t]+=1; if(r.c[t]==0) r.c[t]+=1; WRONG.clear(); signs(r.ch,S); if(r.n=="e0") equation(r.ch,S[0][0],S[0][1]); else { both(R,r.ch,S[0][0],S[0][1],2); } all++; if(wrong()) hit++; else if(miss.size()<200) miss+=" "+std::to_string(f)+":"+std::to_string(r.ch)+":"+r.n; r.c[t]=old; }
    WRONG.clear(); ok&=result("control: one coefficient of one list changed",hit==all,std::to_string(hit)+" of "+std::to_string(all)+" changes noticed"+miss+"; lists that are never used: "+std::to_string(idle));
    int two=0; for(CHANGE=1;CHANGE<=2;CHANGE++){ WRONG.clear(); Ref<Fp> Q(P); both(Q,0,1,1,1); long a=wrong(); WRONG.clear(); both(Q,0,1,1,2); two+=(a&&wrong()); } CHANGE=0; first::CF=5; WRONG.clear(); both(R,0,1,1,1); two+=wrong()>0; first::CF=4; WRONG.clear(); ok&=result("control: 4n, 6v in the definition; a constant of cover.cpp",two==3,std::to_string(two)+" of 3 changes noticed"); }
  printf("%s: exact_programs\n",ok?"ALL PASSED":"OPEN"); return !ok; }
