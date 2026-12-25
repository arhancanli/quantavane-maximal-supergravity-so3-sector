// Branch and bound with interval arithmetic for a system of polynomial equations and inequalities in six variables, in 20 charts. Tests only: nothing is stated beyond the printed lines.
// A box is closed if on the whole box one of the equations has no zero, or one of the inequalities fails, or the tested function is positive, or the box belongs to another chart; otherwise it is halved.
// Numbers S are "value times powers of base variables": common powers cancel, so faces where a base variable is 0 belong to the boxes.
#include <random>
#include <ctime>
#include <string>

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cstring>
static const double UE=2.3e-16, UT=1e-300;
static inline double up(double x){return x+std::fabs(x)*UE+UT;}
static inline double dn(double x){return x-std::fabs(x)*UE-UT;}
struct I{double l,h; I(){l=h=0;} I(double x):l(x),h(x){} I(double a,double b):l(a),h(b){}};
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
static inline I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h; return I(dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s))));}
static inline I inv(I a){ if(a.l<=0&&a.h>=0) return I(-INFINITY,INFINITY); return I(dn(1/a.h),up(1/a.l)); }
static inline I operator/(I a,I b){return a*inv(b);}
static inline I sq(I a){double p=a.l*a.l,q=a.h*a.h; if(a.l<=0&&a.h>=0) return I(0,up(std::max(p,q))); return I(std::max(0.,dn(std::min(p,q))),up(std::max(p,q)));}
static inline I isq(I a){return I(a.l<=0?0:std::max(0.,dn(std::sqrt(a.l))),a.h<=0?0:up(std::sqrt(a.h)));}
static inline double mid(I a){return .5*(a.l+a.h);} static inline double wid(I a){return a.h-a.l;}
static inline double sq(double a){return a*a;} static inline double isq(double a){return std::sqrt(a>0?a:0);}
const int NV=7;
struct J{I v; I d[NV]; bool ok; J():ok(true){} J(double x):v(x),ok(true){} J(I x):v(x),ok(true){} };
static inline J operator+(const J&a,const J&b){J r; r.v=a.v+b.v; for(int i=0;i<NV;i++) r.d[i]=a.d[i]+b.d[i]; r.ok=a.ok&&b.ok; return r;}
static inline J operator-(const J&a,const J&b){J r; r.v=a.v-b.v; for(int i=0;i<NV;i++) r.d[i]=a.d[i]-b.d[i]; r.ok=a.ok&&b.ok; return r;}
static inline J operator-(const J&a){J r; r.v=-a.v; for(int i=0;i<NV;i++) r.d[i]=-a.d[i]; r.ok=a.ok; return r;}
static inline J operator*(const J&a,const J&b){J r; r.v=a.v*b.v; for(int i=0;i<NV;i++) r.d[i]=a.d[i]*b.v+a.v*b.d[i]; r.ok=a.ok&&b.ok; return r;}
static inline J operator*(double c,const J&b){J r; I k(c); r.v=k*b.v; for(int i=0;i<NV;i++) r.d[i]=k*b.d[i]; r.ok=b.ok; return r;}
static inline J operator+(const J&a,double c){J r=a; r.v=a.v+I(c); return r;} static inline J operator+(double c,const J&a){return a+c;} static inline J operator-(const J&a,double c){return a+(-c);} static inline J operator-(double c,const J&a){return (-a)+c;}
static inline J sq(const J&a){J r; r.v=sq(a.v); for(int i=0;i<NV;i++) r.d[i]=I(2)*a.v*a.d[i]; r.ok=a.ok; return r;}
static inline J operator/(const J&a,const J&b){J r; I q=inv(b.v); r.v=a.v*q; for(int i=0;i<NV;i++) r.d[i]=(a.d[i]-r.v*b.d[i])*q; r.ok=a.ok&&b.ok&&!(b.v.l<=0&&b.v.h>=0); return r;}
static inline J isq(const J&a){J r; r.v=isq(a.v); r.ok=a.ok&&a.v.l>0; if(r.ok){I q=inv(I(2)*r.v); for(int i=0;i<NV;i++) r.d[i]=a.d[i]*q;} return r;}
static inline I operator*(double c,I b){return I(c)*b;} static inline I operator+(I a,double c){return a+I(c);} static inline I operator+(double c,I a){return a+I(c);} static inline I operator-(I a,double c){return a-I(c);} static inline I operator-(double c,I a){return I(c)-a;}
template<class X> struct Out{X e0,gr,gi,V,nii,nrr,det,rb,T,D;};

template<class X> struct P2{X p,q;};   
template<class X> P2<X> operator+(const P2<X>&a,const P2<X>&b){return {a.p+b.p,a.q+b.q};}
template<class X> P2<X> operator*(double c,const P2<X>&b){return {c*b.p,c*b.q};}
template<class X> P2<X> mul(const P2<X>&a,const P2<X>&b,const X&Y){return {a.p*b.p,a.p*b.q+a.q*b.p+Y*(a.q*b.q)};}

template<class X> struct Rx{static const X*p;}; template<class X> const X* Rx<X>::p=nullptr;   
static const int NB=4;
template<class X> struct Base{static X b[NB];}; template<class X> X Base<X>::b[NB];
static inline double inv(double a){return 1/a;} static inline J inv(const J&a){return J(1.)/a;}
template<class X> X pw(const X&b,int n){ X r(1.); if(n<=0) return r; if(n==1) return b; if(n%2==0) return sq(pw(b,n/2)); return b*pw(b,n-1); }
template<class X> struct S{ X v; int p[NB]; bool z; void zz(){for(int i=0;i<NB;i++) p[i]=0;} S():v(0.),z(true){zz();} S(double c):v(c),z(c==0){zz();} S(const X&x,int a=0,int b=0,int c=0,int d=0):v(x),z(false){p[0]=a;p[1]=b;p[2]=c;p[3]=d;} };
template<class X> S<X> lift(const S<X>&a,int i,int q){ S<X> r=a; if(a.p[i]>q){ r.v=r.v*pw(Base<X>::b[i],a.p[i]-q); r.p[i]=q; } return r; }
template<class X> S<X> operator+(const S<X>&a,const S<X>&b){ if(a.z) return b; if(b.z) return a; S<X> u=a,w=b; for(int i=0;i<NB;i++){ int q=std::min(a.p[i],b.p[i]); u=lift(u,i,q); w=lift(w,i,q); } u.v=u.v+w.v; return u; }
template<class X> S<X> operator-(const S<X>&a){ S<X> r=a; r.v=-a.v; return r; }
template<class X> S<X> operator-(const S<X>&a,const S<X>&b){ return a+(-b); }
template<class X> S<X> operator*(const S<X>&a,const S<X>&b){ if(a.z||b.z) return S<X>(0.); S<X> r=a; r.v=a.v*b.v; for(int i=0;i<NB;i++) r.p[i]+=b.p[i]; return r; }
template<class X> S<X> operator*(double c,const S<X>&b){ if(c==0) return S<X>(0.); S<X> r=b; r.v=c*b.v; return r; }
template<class X> S<X> operator+(const S<X>&a,double c){return a+S<X>(c);} template<class X> S<X> operator+(double c,const S<X>&a){return S<X>(c)+a;}
template<class X> S<X> operator-(const S<X>&a,double c){return a+S<X>(-c);} template<class X> S<X> operator-(double c,const S<X>&a){return S<X>(c)+(-a);}
template<class X> S<X> sq(const S<X>&a){ S<X> r=a; r.v=sq(a.v); for(int i=0;i<NB;i++) r.p[i]*=2; return r; }
template<class X> S<X> isq(const S<X>&a){ S<X> r=a; for(int i=0;i<NB;i++) if(((r.p[i]%2)+2)%2) r=lift(r,i,r.p[i]-1); r.v=isq(r.v); for(int i=0;i<NB;i++) r.p[i]/=2; return r; }
template<class X> S<X> inv(const S<X>&a){ S<X> r=a; r.v=inv(a.v); for(int i=0;i<NB;i++) r.p[i]=-a.p[i]; return r; }
template<class X> S<X> operator/(const S<X>&a,const S<X>&b){ return a*inv(b); }
static double CF=4.;   
template<class X> struct Th{X om,ell,lam,x,mu,C3,S3,SA,PX,OC,s;};
template<class X> void evalBX(const X&a,const X&y,const X&sg,const X&mu,const X&de,const X&zr,const X&C3,const X&s,const X&th,const X&X4,double e,Out<X>&o){
  X a2=sq(a),a4=sq(a2),Y=sq(y),l2=a2*Y; X c6=1.-2.*(Y*sq(sg)); X mu2=sq(mu),s2=sq(s),ms2=mu2*s2; X m2=l2*mu2,nu1=a4*mu2,am2=Y*nu1,n=1.+am2,g=1.-am2,g2=sq(g);
  X sC=sg*C3, w=a*sg*mu*s, bh=de+w, ah=de-w, B1=Y*bh-.5, A1=Y*ah-.5; X I1=sg*th-C3*a*mu*s, I2=sg*th+C3*a*mu*s; X mx=a*mu*th*s; X th2=sq(th);
  X lt1=.25*(a2*X4)+a4*ms2, ld1=.25*(a2*X4)-a4*ms2; X lt=a2*th2+a4*Y*ms2, ld=a2*th2-a4*Y*ms2; X qh=16.*mu2+4.*(a2*ms2)+X4;
  o.e0=2.*nu1+2.*(g*bh)-a2*X4-8.*(a2*mu2)-4.*(a4*ms2);
  X ki=12.*(12.*(a2*bh*(Y*bh-1.))-52.*(a2*sq(I1))-12.*(n*sq(sg))-24.*(n*w)-12.*(nu1*c6)+24.*(nu1*B1));
  X nm=n-a2; X aQ=a4*Y*mu2+a2*lt; X rb=4.*(sq(nm)-36.*aQ); o.rb=rb; X kr=6.*rb-a2*(Y*ki);
  X kx=4.*(g*I1)-12.*(n*I2)-12.*(g*sC)-64.*(a2*B1*I1);
  X wr=g2*c6+a2*(4.*(g*A1)-48.*m2-24.*lt-32.*ld+a2*(12.*m2+6.-24.*(m2*B1)));
  X wi=a2*(12.*(n*I1)-4.*(g*I2)+64.*(a2*mx))-2.*(g2*sC);
  X z2=sq(zr); X cub=c6*(zr*(a4*l2*z2-3.*a2))-2.*(sC*(3.*(a2*l2*z2)-1.))-a4*l2;
  X Ph=12.*(qh*cub)+a2*(kr*z2)+ki-24.*(a2*kx*zr)-12.*(a2*wr*zr)-12.*wi-3.*(a2*rb);
  X hb=2.*nm-12.*(a2*B1*zr)+12.*I1; X D=a2*sq(hb)+(2./9)*Ph; o.D=D; X r=Rx<X>::p?*Rx<X>::p:isq(D); X ka=a*hb+e*r;
  o.V=r+e*(a*(12.*I1-12.*(a2*B1*zr)-2.*n-10.*a2));
  o.gr=12.*(qh*(c6*(3.*(a2*l2*z2)-3.)-12.*(Y*sC*a2*zr)))+(CF/2.)*(kr*zr)-24.*kx-12.*wr-108.*(ka*a*B1);
  o.gi=12.*(qh*(-6.*(a2*c6*zr)-6.*(sC*(a2*l2*z2-1.))))+2.*ki-24.*(a2*kx*zr)-12.*wi+108.*(ka*a*I1);
  o.nii=ki+12.*(qh*(6.*sC-3.*(a2*c6*zr))); o.nrr=kr+12.*(qh*(3.*(c6*a2*l2*zr)-6.*(Y*sC*a2))); X nri=a*(12.*(qh*(-3.*c6-6.*(Y*sC*a2*zr)))-12.*kx); o.det=o.nrr*o.nii-sq(nri);
  X yt=a2*(16.*mu2+2.*(a2*ms2)+X4-4.*(bh*th2)+4.*(B1*a2*ms2)-8.*(I1*mx))-n*(X4+4.*(a2*ms2)); X dq=8.*(n*qh)+4.*yt;
  typedef P2<X> P; X one(1.),zz(0.); P pn{one,nu1},pg{one,-nu1},pa{a2,zz},pB{X(-.5),bh},pA{X(-.5),ah},pc{one,-2.*sq(sg)},plt{.25*a2,lt1},pld{.25*a2,ld1},pm2{zz,a2*mu2};
  P pnm=pn+(-1.)*pa; P pt{(-.125)*a4,a4*(bh*th2-.125*X4-B1*a2*ms2+2.*(I1*mx))}; P pr2{.25*a2,a2*(Y*sq(bh)-bh)-a2*sq(I1)}; P pq{72.*a4,288.*(a4*mu2+a2*lt1)};
  auto M=[&](const P&u,const P&v){return mul(u,v,Y);};
  P rho=2.*M(pn,pnm)+8.*M(pnm,pm2)+M(22.*pn+2.*pa,plt)+12.*pt;
  P Mr=12.*M(pg,pg)+(-24.)*M(M(pnm,pg),pB)+(-24.)*M(pg,pld)+M(24.*pn+(-48.)*pa+24.*plt,M(pg,pc))+M(pA,48.*M(pn,pn)+(-72.)*M(pn,pa)+(-24.)*M(pa,pa)+pq)+M(pr2,264.*pn+48.*pa);
  X rh=rho.p+Y*rho.q; X dR=12.*(n*rb)+48.*(a2*rh); X ki_=12.*(n*ki)+144.*rho.q-12.*Mr.q;   
  X np=n+a2; X big=288.*aQ-96.*sq(n)-72.*(n*a2)-24.*a4; X re2=a2*sq(B1)-l2*sq(I1); X k48=48.*a2-120.*n;
  X kxp=24.*(np*g*I1)-48.*(g*a2*mx)+2.*(sC*g*(24.*lt-48.*np))+I2*big+2.*(B1*I1*a2*k48);
  X wrp=12.*(np*g2*c6)+a2*(24.*(np*g*A1)-24.*(g*re2)+(24.*lt-48.*np)*g+B1*big+ld*k48);
  X wip=-24.*(np*g2*sC)-24.*(np*g*I2*a2)+48.*(g*B1*I1*a4)-I1*a2*big-2.*(a4*mx*k48);
  X dPh=12.*(dq*cub)+a2*((6.*dR-a2*(Y*ki_))*z2)+ki_-24.*(a2*kxp*zr)-12.*(a2*wrp*zr)-12.*wip-3.*(a2*dR);
  X eb=sq(np)-4.*aQ; X dh=12.*eb+12.*(a2*(2.*lt-np))-24.*(n*(a2*B1*zr-I1))+24.*(a2*(ld*zr-2.*mx));
  o.T=dPh+9.*(ka*a*dh)-216.*(e*(a*r*eb));
}
template<class X> void evalG(const Th<X>&t,const X&zr,double e,Out<X>&o){
  const X&om=t.om,&ell=t.ell,&lam=t.lam,&x=t.x,&mu=t.mu,&C3=t.C3,&S3=t.S3,&SA=t.SA,&s=t.s;
  X a=om*ell,a2=sq(a),l2=sq(ell),o2=sq(om); X c6=1.-2.*sq(S3); X m2=l2*sq(mu); X am2=a2*m2; X n=1.+am2,g=1.-am2,g2=sq(g);
  X ms=ell*mu*s, S3ms=S3*ms; X x2=sq(x),sm=a2*sq(mu*s); X th=x2+sm, dt=x2-sm; X qh=16.*sq(mu)+4.*th-o2; X Qh=sq(mu)+th;
  X B1=t.PX+S3ms, A1=t.PX-S3ms; X oc=t.OC*ms; X I1=S3*x-oc, I2=S3*x+oc; X mxs=mu*x*s;
  o.e0=2.*(g*B1)+n+a2-8.*m2-4.*(l2*th);
  X ki=12.*(12.*(a2*sq(B1))-3.*a2-52.*(l2*sq(I1))-12.*(n*sq(S3))-24.*(n*S3ms)-12.*(am2*c6)+24.*(am2*B1));
  X nm=n-a2; X rb=4.*(sq(nm)-36.*(a2*l2*Qh)); o.rb=rb; X kr=6.*rb-a2*ki; X SO=t.OC*S3;
  X kx=4.*(g*I1)-12.*(n*I2)-12.*(g*SO)-64.*(a2*B1*I1);
  X wr=g2*c6+a2*(4.*(g*A1)-48.*m2-24.*(l2*th)-32.*(l2*dt)+a2*(12.*m2+6.-24.*(m2*B1)));
  X wi=-2.*(g2*SA)+l2*(12.*(n*I1)-4.*(g*I2)+64.*(a2*ell*mxs));
  X z2=sq(zr), L2=sq(lam);
  X cub=c6*(zr*(l2*l2*a2*z2-3.*(l2*L2)))-2.*(SA*(lam*(3.*(l2*a2*z2)-L2)))-l2*l2*a2;
  X Ph=12.*(qh*cub)+l2*(kr*z2)+ki*L2-24.*(l2*kx*lam*zr)-12.*(l2*wr*zr)-12.*(lam*wi)-3.*(l2*rb);
  X hb=2.*nm-12.*(a2*B1*zr)+12.*(I1*lam); X D=l2*sq(hb)+(2./9)*Ph; o.D=D; X r=Rx<X>::p?*Rx<X>::p:isq(D); X ka=ell*hb+e*r;
  o.V=r+e*(ell*(12.*(I1*lam)-12.*(a2*B1*zr)-2.*n-10.*a2));
  o.gr=12.*(qh*(c6*(3.*(l2*a2*z2)-3.*L2)-12.*(SA*a2*zr*lam)))+(CF/2.)*(kr*zr)-24.*(kx*lam)-12.*wr-108.*(ka*o2*ell*B1);
  o.gi=12.*(qh*(-6.*(l2*c6*zr*lam)-6.*(SA*(l2*a2*z2-L2))))+2.*(ki*lam)-24.*(l2*kx*zr)-12.*wi+108.*(ka*ell*I1);
  o.nii=ki+12.*(qh*(6.*(SA*lam)-3.*(l2*c6*zr))); o.nrr=kr+12.*(qh*(3.*(c6*l2*a2*zr)-6.*(SA*a2*lam))); X nri=ell*(12.*(qh*(-3.*(c6*lam)-6.*(SA*a2*zr)))-12.*kx); o.det=o.nrr*o.nii-sq(nri);
  X tau=a2*(B1*dt+2.*(ell*I1*mxs)); X yt=a2*(16.*sq(mu)+2.*th)+o2*n-o2*a2-4.*(n*th)-4.*tau; X dq=8.*(n*qh)+4.*yt;
  X rho=2.*(n*nm)+8.*(nm*m2)+(22.*n+2.*a2)*(l2*th)+12.*(l2*tau); X dR=12.*(n*rb)+48.*(a2*rho); X q288=288.*(a2*l2*Qh);
  X re2=a2*sq(B1)-l2*sq(I1);
  X Mr=12.*g2-24.*(nm*g*B1)-24.*(g*l2*dt)+(24.*n-48.*a2+24.*(l2*th))*(g*c6)+A1*(48.*sq(n)-72.*(n*a2)-24.*sq(a2)+q288)+re2*(264.*n+48.*a2);
  X kip=12.*(n*ki)+144.*rho-12.*Mr; X np=n+a2; X big=q288-96.*sq(n)-72.*(n*a2)-24.*sq(a2);
  X kxp=24.*(np*g*I1)-48.*(g*a2*ell*mxs)+2.*(SO*g*(24.*(l2*th)-48.*np))+I2*big+2.*(B1*I1*a2*(48.*a2-120.*n));
  X wrp=12.*(np*g2*c6)+a2*(24.*(np*g*A1)-24.*(g*re2)+(24.*(l2*th)-48.*np)*g+B1*big+l2*dt*(48.*a2-120.*n));
  X wip=-24.*(np*g2*SA)-24.*(np*g*I2*l2)+48.*(g*B1*I1*l2*a2)-I1*l2*big-2.*(l2*ell*a2*mxs*(48.*a2-120.*n));
  X dPh=12.*(dq*cub)+l2*((6.*dR-a2*kip)*z2)+kip*L2-24.*(l2*kxp*lam*zr)-12.*(l2*wrp*zr)-12.*(lam*wip)-3.*(l2*dR);
  X eb=sq(np)-4.*(a2*l2*Qh);
  X dh=12.*eb+12.*(a2*(2.*(l2*th)-np))-24.*(n*(a2*B1*zr-I1*lam))+24.*(a2*(l2*dt*zr-2.*(ell*mxs*lam)));
  o.T=dPh+9.*(ka*ell*dh)-216.*(e*(ell*r*eb));
}
template<class X> struct OutZ{X Gi0,ei,Pc,e0,rb,lo,hi,G0,Dz0,DzP,h1,cf,vz,Lz,E1,E2,Tq,dhz,el,ebk;};
template<class X> void evalZ(const Th<X>&t,const X&kz,double sz,OutZ<X>&o){
  const X&om=t.om,&ell=t.ell,&lam=t.lam,&x=t.x,&mu=t.mu,&C3=t.C3,&S3=t.S3,&SA=t.SA,&s=t.s;
  X a=om*ell,a2=sq(a),l2=sq(ell),o2=sq(om);
  X c6=1.-2.*sq(S3);
  X m2=l2*sq(mu);
  X am2=a2*m2;
  X n=1.+am2,g=1.-am2,g2=sq(g);
  X ms=ell*mu*s, S3ms=S3*ms;
  X x2=sq(x),sm=a2*sq(mu*s);
  X th=x2+sm, dt=x2-sm;
  X qh=16.*sq(mu)+4.*th-o2;
  X Qh=sq(mu)+th;
  X B1=t.PX+S3ms, A1=t.PX-S3ms;
  X oc=t.OC*ms;
  X I1=S3*x-oc, I2=S3*x+oc;
  X mxs=mu*x*s;
  o.e0=2.*(g*B1)+n+a2-8.*m2-4.*(l2*th);
  X ki=12.*(12.*(a2*sq(B1))-3.*a2-52.*(l2*sq(I1))-12.*(n*sq(S3))-24.*(n*S3ms)-12.*(am2*c6)+24.*(am2*B1));
  X nm=n-a2;
  X rb=4.*(sq(nm)-36.*(a2*l2*Qh));
  o.rb=rb;
  X kr=6.*rb-a2*ki;
  X SO=t.OC*S3;
  X kx=4.*(g*I1)-12.*(n*I2)-12.*(g*SO)-64.*(a2*B1*I1);
  X wr=g2*c6+a2*(4.*(g*A1)-48.*m2-24.*(l2*th)-32.*(l2*dt)+a2*(12.*m2+6.-24.*(m2*B1)));
  X wi=-2.*(g2*SA)+l2*(12.*(n*I1)-4.*(g*I2)+64.*(a2*ell*mxs));
  X tau=a2*(B1*dt+2.*(ell*I1*mxs));
  X yt=a2*(16.*sq(mu)+2.*th)+o2*n-o2*a2-4.*(n*th)-4.*tau;
  X dq=8.*(n*qh)+4.*yt;
  X rho=2.*(n*nm)+8.*(nm*m2)+(22.*n+2.*a2)*(l2*th)+12.*(l2*tau);
  X dR=12.*(n*rb)+48.*(a2*rho);
  X q288=288.*(a2*l2*Qh);
  X re2=a2*sq(B1)-l2*sq(I1);
  X Mr=12.*g2-24.*(nm*g*B1)-24.*(g*l2*dt)+(24.*n-48.*a2+24.*(l2*th))*(g*c6)+A1*(48.*sq(n)-72.*(n*a2)-24.*sq(a2)+q288)+re2*(264.*n+48.*a2);
  X kip=12.*(n*ki)+144.*rho-12.*Mr;
  X np=n+a2;
  X big=q288-96.*sq(n)-72.*(n*a2)-24.*sq(a2);
  X kxp=24.*(np*g*I1)-48.*(g*a2*ell*mxs)+2.*(SO*g*(24.*(l2*th)-48.*np))+I2*big+2.*(B1*I1*a2*(48.*a2-120.*n));
  X wrp=12.*(np*g2*c6)+a2*(24.*(np*g*A1)-24.*(g*re2)+(24.*(l2*th)-48.*np)*g+B1*big+l2*dt*(48.*a2-120.*n));
  X wip=-24.*(np*g2*SA)-24.*(np*g*I2*l2)+48.*(g*B1*I1*l2*a2)-I1*l2*big-2.*(l2*ell*a2*mxs*(48.*a2-120.*n));
  X eb=sq(np)-4.*(a2*l2*Qh);
  X L2=sq(lam); X w=sz*kz; X qs=72.*(qh*SA*lam); X lin=36.*(qh*c6*L2)+24.*(kx*lam)+12.*wr;
  o.Gi0=sq(w)*(72.*(qh*SA*L2)+2.*(ki*lam)-12.*wi)-72.*(qh*SA*l2*a2)-w*(72.*(qh*l2*c6*lam)+24.*(l2*kx)); o.ei=108.*(w*ell*I1); o.Pc=36.*(qh*c6*l2*a2); o.hi=a2*(ki+qs); o.lo=a2*qs-kr; o.G0=2.*kr-2.*(a2*qs)-w*lin; o.h1=ell*(w*(2.*nm+12.*(I1*lam))-12.*(a2*B1)); o.cf=108.*(o2*ell*B1);
  o.Dz0=(2./9)*(l2*(kr-a2*qs)-w*(l2*lin)+sq(w)*(24.*(qh*SA*L2*lam)-12.*(qh*l2*l2*a2)+ki*L2-12.*(lam*wi)-3.*(l2*rb))); o.DzP=(2./27)*l2;
  o.vz=ell*(kz*(12.*(I1*lam)-2.*n-10.*a2)-12.*(sz*(a2*B1))); o.Lz=sz*(a2*B1)-kz*(I1*lam);
  o.E1=-12.*(sz*(l2*wr))-kz*(12.*(lam*wi)+24.*(qh*l2*l2*a2)+6.*(l2*rb)); o.E2=108.*(l2*(4.*n+8.*a2)*(a2*kz+o.Lz));
  o.Tq=l2*(6.*dR-a2*kip)-w*(24.*(l2*kxp*lam)+12.*(l2*wrp))+sq(w)*(kip*L2-12.*(lam*wip)-3.*(l2*dR));
  o.dhz=ell*(w*(12.*eb+12.*(a2*(2.*(l2*th)-np))+24.*(n*I1*lam)-48.*(a2*ell*mxs*lam))-24.*(n*a2*B1)+24.*(a2*l2*dt)); o.ebk=ell*eb*kz; }
template<class X> void evalZB(const X&a,const X&y,const X&sg,const X&mu,const X&de,const X&kz,const X&C3,const X&s,const X&th,const X&X4,double sz,OutZ<X>&o){
  X a2=sq(a),a4=sq(a2),Y=sq(y),l2=a2*Y;
  X c6=1.-2.*(Y*sq(sg));
  X mu2=sq(mu),s2=sq(s),ms2=mu2*s2;
  X m2=l2*mu2,nu1=a4*mu2,am2=Y*nu1,n=1.+am2,g=1.-am2,g2=sq(g);
  X sC=sg*C3, w=a*sg*mu*s, bh=de+w, ah=de-w, B1=Y*bh-.5, A1=Y*ah-.5;
  X I1=sg*th-C3*a*mu*s, I2=sg*th+C3*a*mu*s;
  X mx=a*mu*th*s;
  X th2=sq(th);
  X lt1=.25*(a2*X4)+a4*ms2, ld1=.25*(a2*X4)-a4*ms2;
  X lt=a2*th2+a4*Y*ms2, ld=a2*th2-a4*Y*ms2;
  X qh=16.*mu2+4.*(a2*ms2)+X4;
  o.e0=2.*nu1+2.*(g*bh)-a2*X4-8.*(a2*mu2)-4.*(a4*ms2);
  X ki=12.*(12.*(a2*bh*(Y*bh-1.))-52.*(a2*sq(I1))-12.*(n*sq(sg))-24.*(n*w)-12.*(nu1*c6)+24.*(nu1*B1));
  X nm=n-a2;
  X aQ=a4*Y*mu2+a2*lt;
  X rb=4.*(sq(nm)-36.*aQ);
  o.rb=rb;
  X kr=6.*rb-a2*(Y*ki);
  X kx=4.*(g*I1)-12.*(n*I2)-12.*(g*sC)-64.*(a2*B1*I1);
  X wr=g2*c6+a2*(4.*(g*A1)-48.*m2-24.*lt-32.*ld+a2*(12.*m2+6.-24.*(m2*B1)));
  X wi=a2*(12.*(n*I1)-4.*(g*I2)+64.*(a2*mx))-2.*(g2*sC);
  X yt=a2*(16.*mu2+2.*(a2*ms2)+X4-4.*(bh*th2)+4.*(B1*a2*ms2)-8.*(I1*mx))-n*(X4+4.*(a2*ms2));
  X dq=8.*(n*qh)+4.*yt;
  typedef P2<X> P;
  X one(1.),zz(0.);
  P pn{one,nu1},pg{one,-nu1},pa{a2,zz},pB{X(-.5),bh},pA{X(-.5),ah},pc{one,-2.*sq(sg)},plt{.25*a2,lt1},pld{.25*a2,ld1},pm2{zz,a2*mu2};
  P pnm=pn+(-1.)*pa;
  P pt{(-.125)*a4,a4*(bh*th2-.125*X4-B1*a2*ms2+2.*(I1*mx))};
  P pr2{.25*a2,a2*(Y*sq(bh)-bh)-a2*sq(I1)};
  P pq{72.*a4,288.*(a4*mu2+a2*lt1)};
  auto M=[&](const P&u,const P&v){return mul(u,v,Y);};
  P rho=2.*M(pn,pnm)+8.*M(pnm,pm2)+M(22.*pn+2.*pa,plt)+12.*pt;
  P Mr=12.*M(pg,pg)+(-24.)*M(M(pnm,pg),pB)+(-24.)*M(pg,pld)+M(24.*pn+(-48.)*pa+24.*plt,M(pg,pc))+M(pA,48.*M(pn,pn)+(-72.)*M(pn,pa)+(-24.)*M(pa,pa)+pq)+M(pr2,264.*pn+48.*pa);
  X rh=rho.p+Y*rho.q;
  X dR=12.*(n*rb)+48.*(a2*rh);
  X ki_=12.*(n*ki)+144.*rho.q-12.*Mr.q;
  X np=n+a2;
  X big=288.*aQ-96.*sq(n)-72.*(n*a2)-24.*a4;
  X re2=a2*sq(B1)-l2*sq(I1);
  X k48=48.*a2-120.*n;
  X kxp=24.*(np*g*I1)-48.*(g*a2*mx)+2.*(sC*g*(24.*lt-48.*np))+I2*big+2.*(B1*I1*a2*k48);
  X wrp=12.*(np*g2*c6)+a2*(24.*(np*g*A1)-24.*(g*re2)+(24.*lt-48.*np)*g+B1*big+ld*k48);
  X wip=-24.*(np*g2*sC)-24.*(np*g*I2*a2)+48.*(g*B1*I1*a4)-I1*a2*big-2.*(a4*mx*k48);
  X eb=sq(np)-4.*aQ;
  X w_=sz*kz, qs=72.*(qh*sC), lin=36.*(qh*c6)+24.*kx+12.*wr;
  o.Gi0=sq(w_)*(72.*(qh*sC)+2.*ki-12.*wi)-72.*(qh*sC*a2*l2)-w_*(72.*(qh*a2*c6)+24.*(a2*kx)); o.ei=108.*(w_*a*I1); o.Pc=36.*(qh*c6*a2*l2); o.hi=l2*(ki+qs); o.lo=l2*qs-kr; o.G0=2.*kr-2.*(l2*qs)-w_*lin; o.h1=a*(w_*(2.*nm+12.*I1)-12.*(a2*B1)); o.cf=108.*(a*B1);
  o.Dz0=(2./9)*(a2*(kr-l2*qs)-w_*(a2*lin)+sq(w_)*(24.*(qh*sC)-12.*(qh*a4*l2)+ki-12.*wi-3.*(a2*rb))); o.DzP=(2./27)*a2;
  o.vz=a*(kz*(12.*I1-2.*n-10.*a2)-12.*(sz*(a2*B1))); o.Lz=sz*(a2*B1)-kz*I1;
  o.E1=-12.*(sz*(a2*wr))-kz*(12.*wi+24.*(qh*a4*l2)+6.*(a2*rb)); o.E2=108.*(a2*(4.*n+8.*a2)*(a2*kz+o.Lz));
  o.Tq=a2*(6.*dR-a2*(Y*ki_))-w_*(24.*(a2*kxp)+12.*(a2*wrp))+sq(w_)*(ki_-12.*wip-3.*(a2*dR));
  o.dhz=a*(w_*(12.*eb+12.*(a2*(2.*lt-np))+24.*(n*I1)-48.*(a2*mx))-24.*(n*a2*B1)+24.*(a2*ld)); o.ebk=a*eb*kz; }

typedef S<J> SJ; typedef S<I> SI;
struct Box{double l[6],h[6]; int d=0;};
static int ch; static double sC,s2,ee,Z0=512; static int ctrl=0; static const double AMAX=0.508, AL=8, SG=6;
static const int NC=20; static int zi=0; static double s3=1; static const double AZ=0.508; 
static const char*cname[NC]={"c0","c1","c2","c3","c4","c5","c6","c7","c8","c9","c10","c11","c12","c13","c14","c15","c16","c17","c18","c19"};
struct Rg{double l[6],h[6];};
static Rg range0(int c);
static Rg range(int c){ Rg r=range0(c); if(zi){ r.l[5]=0; r.h[5]=1/Z0; } 
  if(c>=11&&c<=13){ bool C=ee>0; r.h[3]=C?2:5; r.l[3]=-r.h[3]; if(c!=13){ r.l[4]=C?-13:-82; r.h[4]=C?25:164; } if(c==12) r.h[2]=C?3.6:5.75; if(c==13){ r.l[1]=C?.05:.02; r.l[2]=0; r.h[4]=C?4:10; r.l[4]=-r.h[4]; } } return r; }
static Rg range0(int c){ double z=Z0; const double q=.72,k=1/AL,sk=0.40825,sA=2.8285; switch(c){
 case 0: return {{0,0,-q,-1,-AL,-z},{AMAX,1,q,1,AL,z}}; case 1: return {{0,0,0,-1,-AL,-z},{AMAX,1,q,1,AL,z}};
 case 2: return {{0,0,-.8,-1,0,-z},{q,1,7,1,k,z}}; case 3: return {{0,0,-.8,-1,0,-z},{AMAX,1,7,1,AL,z}}; case 4: return {{0,0,-.8,-1,0,-z},{q,1,7,1,k,z}};
 case 5: return {{0,0,-5,-2.5,-AL,-z},{1,1,5,2.5,AL,z}}; case 6: return {{0,.138,0,-2.5,-AL,-z},{1,1,q,2.5,AL,z}}; case 7: return {{0,0,-.8,-2.5,0,-z},{q,1,30,2.5,k,z}};
 case 8: return {{0,0,-.8,-2.5,0,-z},{1,1,30,2.5,SG,z}}; case 9: return {{0,0,-.8,-2.5,0,-z},{1,sk,30,2.5,sA,z}}; case 10: return {{0,0,-.8,-2.5,0,-z},{q,1,30,2.5,k,z}};
 case 11: return {{0,0,0,-2.5,-4,-z},{AMAX,1,SG,2.5,20,z}}; case 12: return {{0,0,0,-2.5,-4,-z},{sk,1,3.75,2.5,20,z}}; case 13: return {{0,.05,.1,-2.5,-4,-z},{AMAX,1,q,2.5,20,z}};
 case 14: return {{0,0,0,2,0,-z},{1,.45,40,7.5,2.35,z}}; case 15: return {{0,0,0,2,0,-z},{1,q,1,7.5,2.35,z}}; case 16: return {{0,0,0,2,0,-z},{1,q,20,7.5,2.35,z}};
 case 19: return {{0,0,0,2,0,-z},{q,.05,q,7.5,2.35,z}}; case 17: return {{0,0,0,2,0,-z},{1,1,.025,7.5,2.35,z}}; default: return {{0,0,0,2,0,-z},{q,1,.45,7.5,2.35,z}}; } }
template<class X> struct Ctx{ S<X> a,c,C3,S3,om,ell,lam,SA,y,sg,zr,qh; bool B; };
static bool clampB=false; 
static S<I> rtc(const S<I>&u){ S<I> a=u; for(int i=0;i<NB;i++) if(a.p[i]>0) a=lift(a,i,0); for(int i=0;i<NB;i++) if(a.p[i]<0) return isq(1.-sq(u)); if(clampB&&a.v.l<=.72&&a.v.h>=-.72) a.v=I(std::max(a.v.l,-.72),std::min(a.v.h,.72)); return isq(1.-sq(a)); }
static S<J> rtc(const S<J>&u){ return isq(1.-sq(u)); }
template<class X> void F(const X*v,Out<S<X>>&o,Ctx<X>&w,OutZ<S<X>>*oz=nullptr){
  typedef S<X> Y; X*b=Base<X>::b; auto V=[&](int i,int p=0,int q=0){return Y(v[i],p,q);}; Y one(1.),zr=V(5); w.B=false; if(zi){ b[2]=v[5]; zr=Y(X(s3),0,0,-1); }
  auto rt=[&](const Y&u){return isq(1.-sq(u));};
  if(ch>=11&&ch<=13){ w.B=true; Y a,y=V(1),mu=V(3),de,sg,C3,S3,th,X4;
    if(ch==13){ a=V(0); C3=sC*V(2); S3=rtc(C3); sg=S3/y; th=V(4); de=(C3*th+.5)/sq(y); X4=(4.*sq(th)-1.)/sq(y); }
    else { if(ch==11){ b[0]=v[0]; a=Y(X(1.),1); sg=V(2)*sq(a); } else { b[0]=v[2]; Y t(X(1.),1); a=t*V(0); sg=sq(t); } S3=y*sg; C3=sC*rtc(S3); de=V(4); th=(sq(y)*de-.5)/C3; X4=(sq(sg)-4.*de+4.*(sq(y)*sq(de)))/sq(C3); }
    Y c=a*th, s=rt(c); w.a=a;w.c=c;w.C3=C3;w.S3=S3;w.y=y;w.sg=sg;w.zr=zr; w.qh=16.*sq(mu)+4.*sq(a*mu*s)+X4; if(oz) evalZB<Y>(a,y,sg,mu,de,V(5),C3,s,th,X4,s3,*oz); else evalBX<Y>(a,y,sg,mu,de,zr,C3,s,th,X4,ee,o); return; }
  Th<Y> t; Y c;
  auto Pq=[&](const Y&pi){ t.PX=pi; t.x=pi*t.om/t.C3; };
  if(ch<=4){ t.ell=one; t.lam=V(1); t.mu=V(3); }
  if(ch>=5&&ch<=10){ t.lam=one; t.mu=V(3); if(ch!=8&&ch!=9) t.ell=V(1); }
  switch(ch){
   case 0: case 1: case 5: case 6: { Y al=V(4); t.om=V(0); t.C3=t.om*al; t.S3=rtc(t.C3); t.SA=t.S3*al; if(ch==0||ch==5){ t.x=V(2); c=t.ell*t.x; t.s=rtc(c);} else { t.s=V(2); c=s2*rt(t.s); t.x=c/t.ell; } t.PX=al*t.x; break; }
   case 2: case 7: { b[0]=v[4]; Y k(X(1.),1); t.om=k*V(0); t.C3=sC*V(0); t.S3=rtc(t.C3); t.SA=sC*(t.S3*inv(k)); t.PX=V(2); t.x=sC*(k*V(2)); c=t.ell*t.x; t.s=rt(c); break; }
   case 3: { t.om=V(0); t.S3=t.om*V(4); t.C3=sC*rtc(t.S3); t.SA=V(4)*t.C3; Pq(V(2)); c=t.x; t.s=rt(c); break; }
   case 4: case 10: { b[0]=v[4]; Y k(X(1.),1); t.S3=V(0); t.om=k*V(0); t.C3=sC*rtc(t.S3); t.SA=t.C3*inv(k); Pq(V(2)); c=t.ell*t.x; t.s=rt(c); break; }
   case 8: { b[0]=v[1]; t.ell=Y(X(1.),1); t.om=V(0); Y tau=V(4)*sq(t.ell); t.S3=t.om*tau; t.C3=sC*rtc(t.S3); t.SA=tau*t.C3; Pq(V(2)); c=t.ell*t.x; t.s=rt(c); break; }
   case 9: { b[0]=v[4]; Y k(X(1.),1); t.ell=k*V(1); t.om=V(0); Y tau=sq(k); t.S3=t.om*tau; t.C3=sC*rtc(t.S3); t.SA=tau*t.C3; Pq(V(2)); c=t.ell*t.x; t.s=rt(c); break; }
   case 14: { b[0]=v[0]; Y k(X(1.),1),ik=inv(k); t.ell=ik; t.mu=Y(s2); t.lam=V(4); t.om=sq(k)*k*V(1); t.S3=k*V(1)*V(2); t.C3=sC*rtc(t.S3); t.SA=sq(ik)*V(2)*t.C3; Pq(sq(ik)*V(3)); c=V(1)*V(3)/t.C3; t.s=rtc(c); break; }
   case 15: { b[0]=v[0]; b[1]=v[2]; Y k(X(1.),1),ik=inv(k),cc(X(1.),0,1); t.ell=ik; t.mu=Y(s2); t.lam=V(4); c=sC*cc; t.C3=sC*V(1); Y al=V(1)*cc/V(3); t.om=sq(k)*k*al; t.S3=rtc(t.C3); t.SA=sC*(sq(ik)*ik*inv(cc)*t.S3*V(3)); t.PX=sq(ik)*V(3); t.x=k*c; t.s=rt(c); break; }
   case 17: case 18: { t.mu=Y(s2); t.lam=V(4); Y k,al; if(ch==17){ b[0]=v[0]; b[1]=v[2]; Y t2(X(1.),0,1); k=Y(X(1.),1); t.S3=k*V(1); al=t2*V(1); t.C3=sC*rtc(t.S3); t.SA=sq(inv(k))*inv(t2)*t.C3; } else { b[0]=v[0]; b[1]=v[1]; b[3]=v[2]; Y u(X(1.),1),kp(X(1.),0,1); al=Y(X(1.),0,0,0,1); t.S3=u; k=u*kp; t.C3=sC*rtc(t.S3); t.SA=t.C3*sq(inv(u))*sq(inv(kp))*inv(kp)*inv(al); }
      Y ik=inv(k); t.ell=ik; t.om=sq(k)*k*al; Pq(sq(ik)*V(3)); c=al*V(3)/t.C3; t.s=rtc(c); break; }
   case 19: { b[0]=v[0]; b[1]=v[1]; Y u(X(1.),1),k=u*Y(X(1.),0,1),ik=inv(k); t.ell=ik; t.mu=Y(s2); t.lam=V(4); t.s=V(2); Y cc=rtc(t.s); c=sC*cc; t.S3=u; Y C=rtc(u); t.C3=sC*C; Y al=C*cc/V(3); t.om=sq(k)*k*al; t.SA=sq(ik)*u*ik*t.C3/al; t.PX=sq(ik)*V(3); t.x=k*c; break; }
   default: { b[0]=v[0]; Y k(X(1.),1),ik=inv(k),k3=sq(k)*k; t.ell=ik; t.mu=Y(s2); t.lam=V(4); t.s=V(1); Y cc=rtc(t.s); c=sC*cc; t.S3=k*V(2); Y C=rtc(t.S3); t.C3=sC*C; Y al=C*cc/V(3); t.om=k3*al; t.SA=sq(ik)*V(2)*t.C3/al; t.PX=sq(ik)*V(3); t.x=k*c; break; } }
  t.OC=t.om*t.C3; w.a=t.om*t.ell; w.c=c; w.C3=t.C3; w.S3=t.S3; w.om=t.om; w.ell=t.ell; w.lam=t.lam; w.SA=t.SA; w.zr=zr; w.qh=(16.*sq(t.mu)+4.*(sq(t.x)+sq(w.a*t.mu*t.s))-sq(t.om))*sq(t.lam); if(oz) evalZ<Y>(t,V(5),s3,*oz); else evalG<Y>(t,zr,ee,o); }
static I val(SI a){ for(int i=0;i<NB;i++) if(a.p[i]>0) a=lift(a,i,0); return a.v; } 
static I icos(double p,double q){ const double E=1e-12; double u=std::cos(p),v=std::cos(q),lo=std::min(u,v),hi=std::max(u,v); for(int k=-3;k<=3;k++){ if(p<=2*k*M_PI&&q>=2*k*M_PI) hi=1; if(p<=(2*k+1)*M_PI&&q>=(2*k+1)*M_PI) lo=-1; } return I(lo-E,hi+E); }
static I isin(double p,double q){ return icos(p-M_PI/2,q-M_PI/2); }
static double g3(double u){ u=std::min(1.,std::fabs(u)); return u<1e-5?1./3:std::sin(std::asin(u)/3)/u; }
static bool twochi(const Ctx<I>&w,SI zz){ 
  I C=val(w.C3),Sn=val(w.S3); I c6=1.-2.*sq(Sn),s6=2.*(Sn*C); double lo=std::max(-1.,s6.l),hi=std::min(1.,s6.h); if(lo>hi) return false; int n=0; const double E=1e-12;
  SI fac,num; if(w.B){ fac=sq(w.a)*w.y; num=SI(1.);} else { fac=w.om*sq(w.ell); num=w.lam; }
  double th0,th1; bool small=true;
  if(c6.l>0){ th0=std::asin(lo)/3; th1=std::asin(hi)/3; } else if(c6.h<0){ th0=M_PI-std::asin(hi)/3; th1=M_PI-std::asin(lo)/3; }
  else { small=false; if(lo<=0.5&&hi>=-0.5) return false; double c0=std::acos(std::min(1.,c6.h)),c1=std::acos(std::max(-1.,c6.l)); if(lo>0){ th0=c0/3; th1=c1/3; } else { th0=-c1/3; th1=-c0/3; } }
  auto lab=[&](double p,double q){ SI r=fac*(1.+2.*(zz*SI(icos(p,q))))-2.*(num*SI(isin(p,q))); return r.v.l>=0; };
  if(small){ double m=std::max(std::fabs(lo),std::fabs(hi)),mm=(lo<=0&&hi>=0)?0:std::min(std::fabs(lo),std::fabs(hi)); SI g(I(g3(mm)-E,g3(m)+E)); SI z6,f2; if(w.B){ f2=sq(w.a); z6=2.*(w.sg*w.C3);} else { f2=sq(w.ell); z6=2.*(w.lam*w.SA);} SI r=f2*(1.+2.*(zz*SI(icos(th0,th1))))-2.*(z6*g); if(r.v.l>=0) n++; }
  else if(lab(th0,th1)) n++;
  if(lab(th0+2*M_PI/3,th1+2*M_PI/3)) n++; if(lab(th0-2*M_PI/3,th1-2*M_PI/3)) n++; return n>=2; }
static long cnt[17]; 
static I mv(const J&f,const I&c,const Box&b,const double*m){ if(!f.ok) return f.v; I r=c; for(int i=0;i<6;i++) r=r+f.d[i]*I(dn(b.l[i]-m[i]),up(b.h[i]-m[i])); return I(std::max(r.l,f.v.l),std::min(r.h,f.v.h)); }
static bool fin(const I&a){return std::isfinite(a.l)&&std::isfinite(a.h);}
static int widest(const Box&b){ Rg r=range(ch); int k=0; double t=-1; for(int i=0;i<6;i++){ double u=(b.h[i]-b.l[i])/(i==5&&!zi?10*(1+std::min(std::fabs(b.l[5]),std::fabs(b.h[5]))):r.h[i]-r.l[i]); if(u>t){t=u;k=i;} } return k; }
static double qbound(double q){ return q>=3?44:q>=1?48:q>=.3?57:q>=.1?73:q>=.03?100:q>=.01?137:q>=.003?197:q>=.001?279:400; }
static int dom(const I*vi,const Ctx<I>&wb){ I A=val(wb.a),C3=val(wb.C3),S3=val(wb.S3),c=val(wb.c); if(A.l>AMAX) return 13; if(ch>=5){ double u=val(wb.qh).l; if(u>(wb.B?(ee>0?31:qbound(u*sq(val(wb.y)).l)):95)) return 13; } if(c.l>1||c.h<-1||C3.l>1||C3.h<-1||S3.l>1) return 14; bool P=(ch<=2||(ch>=5&&ch<=7)); if(P&&(C3.l>.72||C3.h<-.72)) return 15; if((ch==3||ch==8||ch==9||ch==11||ch==12||ch==14||ch==16||ch==17)&&S3.l>.72) return 15; if((ch==0||ch==5||ch==14||ch==17||ch==18)&&(c.l>.72||c.h<-.72)) return 15; if(ch==9&&val(wb.ell).l>1) return 15; if(ch==18&&vi[2].l*vi[1].l>.025) return 15;      return -1; }
template<class X> void eqz(const OutZ<S<X>>&o,const S<X>&P,S<X>&G,S<X>&V,S<X>&T,S<X>&E,S<X>&D,S<X>&H){ D=sq(o.h1)+o.Dz0+o.DzP*P; S<X> r=isq(D),k=o.h1+(ee*s3)*r; G=o.G0+P-o.cf*k; V=r+ee*o.vz; T=o.Tq+9.*(k*o.dhz)-216.*(ee*(o.ebk*r)); E=o.E1-o.E2; H=o.Gi0+o.ei*k; }
static int testz(Box&b,int&sv){ 
  for(int rep=0;;rep++){ I vi[6]; for(int i=0;i<6;i++) vi[i]=I(b.l[i],b.h[i]); Out<SI> du; Ctx<I> w; OutZ<SI> o; clampB=true; F<I>(vi,du,w,&o); clampB=false; sv=widest(b); int r=dom(vi,w); if(r>=0) return r;
    if(o.rb.v.h<0) return 4; if(o.e0.v.l>0||o.e0.v.h<0) return 1; if(twochi(w,w.zr)) return 11; I lo=val(o.lo),hi=val(o.hi); if(lo.l>hi.h) return 8; I PP(lo.l,hi.h);
    { I pc=val(o.Pc); if(s3<0) pc=-pc; double i0=dn(1/b.h[5]),i1=b.l[5]>0?up(1/b.l[5]):INFINITY; double l=pc.l>=0?dn(pc.l*i0):(std::isfinite(i1)?dn(pc.l*i1):-INFINITY),h=pc.h<=0?up(pc.h*i0):(std::isfinite(i1)?up(pc.h*i1):INFINITY); PP=I(std::max(PP.l,l),std::min(PP.h,h)); if(PP.l>PP.h) return 8; } 
    if(!fin(PP)) return -1; bool lz=o.Lz.v.l>=0; int why=-1; auto piece=[&](const OutZ<SI>&u,const I&q){ SI G,V,T,E,D,H; eqz<I>(u,SI(q),G,V,T,E,D,H); if(H.v.l>0||H.v.h<0) return 3; if(D.v.h<0) return 10; if(V.v.h<0) return 5; if(G.v.l>0||G.v.h<0) return 2; if(ee>0&&lz&&E.v.h<0) return 12; if(ee<0&&!ctrl&&T.v.l>0) return 9; return -1; };
    if((why=piece(o,PP))>=0) return why; { const int n=8; bool all=true; for(int k=0;k<n&&all;k++){ double u=PP.l+(PP.h-PP.l)*k/n,w1=k==n-1?PP.h:PP.l+(PP.h-PP.l)*(k+1)/n; why=piece(o,I(k?u:PP.l,w1)); if(why<0) all=false; } if(all) return why; }
    J v[6]; double m[6]; I mc[6]; for(int i=0;i<6;i++){ v[i]=J(vi[i]); v[i].d[i]=I(1.); m[i]=.5*(b.l[i]+b.h[i]); mc[i]=I(m[i]); }
    Out<SJ> dj; Ctx<J> wj; OutZ<SJ> oj; F<J>(v,dj,wj,&oj); SJ GJ,VJ,TJ,EJ,DJ,HJ; eqz<J>(oj,SJ(J(PP)),GJ,VJ,TJ,EJ,DJ,HJ); Ctx<I> wc; OutZ<SI> oc; F<I>(mc,du,wc,&oc); SI Gc,Vc,Tc,Ec,Dc,Hc; eqz<I>(oc,SI(PP),Gc,Vc,Tc,Ec,Dc,Hc);
    auto ok=[&](const SJ&f,const SI&c){ if(!f.v.ok||!fin(c.v)) return false; for(int i=0;i<6;i++) if(!fin(f.v.d[i])) return false; return true; }; double w6[6]; for(int i=0;i<6;i++) w6[i]=b.h[i]-b.l[i];
    double sm[6]={0,0,0,0,0,0}; auto add=[&](const SJ&f,double g){ if(!f.v.ok) return; double t=0,u[6]; for(int i=0;i<6;i++){ u[i]=std::max(std::fabs(f.v.d[i].l),std::fabs(f.v.d[i].h))*w6[i]; t+=u[i]; } if(t>0&&std::isfinite(t)) for(int i=0;i<6;i++) sm[i]+=g*u[i]/t; };
    if(ok(GJ,Gc)){ I e=mv(GJ.v,Gc.v,b,m); if(e.l>0||e.h<0) return 2; } if(ok(HJ,Hc)){ I e=mv(HJ.v,Hc.v,b,m); if(e.l>0||e.h<0) return 3; } if(ok(VJ,Vc)&&mv(VJ.v,Vc.v,b,m).h<0) return 5; if(ee>0&&o.Lz.v.l>=0&&ok(EJ,Ec)&&mv(EJ.v,Ec.v,b,m).h<0) return 12; if(ee<0&&!ctrl&&ok(TJ,Tc)&&mv(TJ.v,Tc.v,b,m).l>0) return 9;
    bool shr=false; if(ok(oj.e0,oc.e0)){ I e=mv(oj.e0.v,oc.e0.v,b,m); if(e.l>0||e.h<0) return 1; for(int i0=0;i0<6;i0++){ I dp=oj.e0.v.d[i0]; if(!(dp.l>0||dp.h<0)) continue; I q=oc.e0.v; for(int i=0;i<6;i++) if(i!=i0) q=q+oj.e0.v.d[i]*I(dn(b.l[i]-m[i]),up(b.h[i]-m[i])); I nx=-(q/dp); if(!fin(nx)) continue; double l=dn(m[i0]+nx.l),h=up(m[i0]+nx.h); if(l>b.h[i0]||h<b.l[i0]) return 1; double ol=b.l[i0],oh=b.h[i0]; b.l[i0]=std::max(ol,l); b.h[i0]=std::min(oh,h); if(b.h[i0]-b.l[i0]<.7*(oh-ol)) shr=true; } }
    if(shr&&rep<4) continue; add(GJ,1); add(oj.e0,.5); if(ee<0) add(TJ,1); add(VJ,.3); double bst=0; int k=-1; for(int i=0;i<6;i++) if(std::isfinite(sm[i])){ double t=w6[i]>0?sm[i]*(b.h[i]-b.l[i])/w6[i]:0; if(t>bst){bst=t;k=i;} } if(k>=0&&b.d%3!=2) sv=k; return -1; } }
static int test(Box&b,int&sv){ if(zi==3) return testz(b,sv);
  for(int rep=0;rep<4;rep++){
    I vi[6]; for(int i=0;i<6;i++) vi[i]=I(b.l[i],b.h[i]); Out<SI> ob; Ctx<I> wb; clampB=true; F<I>(vi,ob,wb); clampB=false;
    I A=val(wb.a),C3=val(wb.C3),S3=val(wb.S3),c=val(wb.c); if(A.l>AMAX) return 13; if(ch>=5){ double u=val(wb.qh).l; if(u>(wb.B?(ee>0?31:qbound(u*sq(val(wb.y)).l)):95)) return 13; } if(c.l>1||c.h<-1||C3.l>1||C3.h<-1||S3.l>1) return 14;
    bool P=(ch<=2||(ch>=5&&ch<=7)); if(P&&(C3.l>.72||C3.h<-.72)) return 15; if((ch==3||ch==8||ch==9||ch==11||ch==12||ch==14||ch==16||ch==17)&&S3.l>.72) return 15; if((ch==0||ch==5||ch==14||ch==17||ch==18)&&(c.l>.72||c.h<-.72)) return 15; if(ch==9&&val(wb.ell).l>1) return 15; if(ch==18&&vi[2].l*vi[1].l>.025) return 15;
    if(twochi(wb,wb.zr)) return 11; if(ob.D.v.h<0) return 10; if(ob.rb.v.h<0) return 4; if(ob.e0.v.l>0||ob.e0.v.h<0) return 1;
    J v[6]; double m[6]; I mc[6]; for(int i=0;i<6;i++){ v[i]=J(vi[i]); v[i].d[i]=I(1.); m[i]=.5*(b.l[i]+b.h[i]); mc[i]=I(m[i]); }
    Out<SJ> o; Ctx<J> wj; F<J>(v,o,wj); Out<SI> cc; Ctx<I> wc; F<I>(mc,cc,wc); bool cok=cc.D.v.l>0;
    const J*f[9]={&o.e0.v,&o.gr.v,&o.gi.v,&o.rb.v,&o.V.v,&o.nii.v,&o.nrr.v,&o.det.v,&o.T.v}; const I*fc[9]={&cc.e0.v,&cc.gr.v,&cc.gi.v,&cc.rb.v,&cc.V.v,&cc.nii.v,&cc.nrr.v,&cc.det.v,&cc.T.v}; I e[9]; bool use[9];
    for(int k=0;k<9;k++){ bool need=(k==1||k==2||k==4||k==8); use[k]=f[k]->ok&&(cok||!need)&&fin(*fc[k]); for(int i=0;i<6&&use[k];i++) if(!fin(f[k]->d[i])) use[k]=false; e[k]=use[k]?mv(*f[k],*fc[k],b,m):f[k]->v; }
    int K0=(ctrl==0||ctrl==2)?9:8;   
    for(int k=0;k<3;k++) if(e[k].l>0||e[k].h<0) return 1+k;
    for(int k=3;k<8;k++){ if((ctrl==3&&k!=4)||(ctrl==4&&k==4)) continue; if(e[k].h<0) return 1+k; } if(K0==9){ if(ctrl==2){ if(e[8].h<0) return 9; } else if(e[8].l>0) return 9; }
    if(use[0]&&rep<3){ bool sh0=false; for(int i0=0;i0<6;i0++){ I dp=o.e0.v.d[i0]; if(!(dp.l>0||dp.h<0)) continue; I q=cc.e0.v; for(int i=0;i<6;i++) if(i!=i0) q=q+o.e0.v.d[i]*I(dn(b.l[i]-m[i]),up(b.h[i]-m[i])); I nx=-(q/dp); if(!fin(nx)) continue; double l=dn(m[i0]+nx.l),h=up(m[i0]+nx.h); if(l>b.h[i0]||h<b.l[i0]) return 1; double ol=b.l[i0],oh=b.h[i0]; b.l[i0]=std::max(ol,l); b.h[i0]=std::min(oh,h); if(b.h[i0]-b.l[i0]<.7*(oh-ol)) sh0=true; } if(sh0) continue; } 
    if(!(ob.D.v.l>0)&&ob.D.v.h>0&&std::isfinite(ob.D.v.h)){ 
      SI r0=isq(ob.D); double rh=up(r0.v.h); J rj(I(0.,rh)); rj.d[6]=I(1.); SJ rsJ(rj); SI rsI(I(.5*rh)); for(int i=0;i<NB;i++) rsJ.p[i]=rsI.p[i]=r0.p[i];
      Out<SJ> q; Ctx<J> wq; Rx<SJ>::p=&rsJ; F<J>(v,q,wq); Rx<SJ>::p=nullptr; Out<SI> qc; Ctx<I> wr; Rx<SI>::p=&rsI; F<I>(mc,qc,wr); Rx<SI>::p=nullptr;
      const SJ*fq[5]={&q.gr,&q.gi,&q.V,&q.T,&q.D}; const SI*fk[5]={&qc.gr,&qc.gi,&qc.V,&qc.T,&qc.D}; bool good=true; I ba[5];
      for(int k=0;k<5&&good;k++){ if(!fq[k]->v.ok||!fin(fk[k]->v)) good=false; for(int i=0;i<7&&good;i++) if(!fin(fq[k]->v.d[i])) good=false; if(good){ ba[k]=fk[k]->v; for(int i=0;i<6;i++) ba[k]=ba[k]+fq[k]->v.d[i]*I(dn(b.l[i]-m[i]),up(b.h[i]-m[i])); } }
      if(good){ bool all=true; int why=10; const int n=4; for(int k=0;k<n&&all;k++){ I rk(rh*k/n,k==n-1?rh:rh*(k+1)/n),dr(dn(rk.l-.5*rh),up(rk.h-.5*rh)); auto at=[&](int j){ return ba[j]+fq[j]->v.d[6]*dr; }; SI Dk=qc.D,rs=rsI; Dk.v=ba[4]; rs.v=rk; SI df=Dk-sq(rs); if(df.v.l>0||df.v.h<0) continue;
          I u=at(0); if(u.l>0||u.h<0){ why=2; continue; } u=at(1); if(u.l>0||u.h<0){ why=3; continue; } u=at(2); if(u.h<0&&ctrl!=4){ why=5; continue; } u=at(3); if((ctrl==0&&u.l>0)||(ctrl==2&&u.h<0)){ why=9; continue; } all=false; } if(all) return why; } }
    double sm[6],w[6]; for(int i=0;i<6;i++){ sm[i]=0; w[i]=b.h[i]-b.l[i]; } bool allok=use[0]&&use[1]&&use[2];
    for(int k=0;k<9;k++) if(f[k]->ok){ double t=0,u[6]; for(int i=0;i<6;i++){ u[i]=std::max(std::fabs(f[k]->d[i].l),std::fabs(f[k]->d[i].h))*w[i]; t+=u[i]; } if(t>0&&std::isfinite(t)) for(int i=0;i<6;i++) sm[i]+=u[i]/t*((k<3||k==8)?1.:.25); }
    if(o.D.v.ok&&!(ob.D.v.l>0)){ double t=0,u[6]; for(int i=0;i<6;i++){ u[i]=std::max(std::fabs(o.D.v.d[i].l),std::fabs(o.D.v.d[i].h))*w[i]; t+=u[i]; } if(t>0&&std::isfinite(t)) for(int i=0;i<6;i++) sm[i]+=6*u[i]/t; } 
    bool shr=false;
    if(allok){ double M[3][6]; for(int k=0;k<3;k++) for(int i=0;i<6;i++) M[k][i]=mid(f[k]->d[i]); double best=0; int q[3]={0,1,2}; for(int i=0;i<6;i++) for(int j=i+1;j<6;j++) for(int l=j+1;l<6;l++){ double d=M[0][i]*(M[1][j]*M[2][l]-M[1][l]*M[2][j])-M[0][j]*(M[1][i]*M[2][l]-M[1][l]*M[2][i])+M[0][l]*(M[1][i]*M[2][j]-M[1][j]*M[2][i]); d=std::fabs(d)*w[i]*w[j]*w[l]; if(d>best){best=d;q[0]=i;q[1]=j;q[2]=l;} }
      if(best>0){ double Q[3][6]; for(int k=0;k<3;k++) for(int j=0;j<3;j++){ Q[k][j]=M[k][q[j]]; Q[k][3+j]=(k==j); } bool sing=false; for(int p=0;p<3;p++){ int r=p; for(int k=p;k<3;k++) if(std::fabs(Q[k][p])>std::fabs(Q[r][p])) r=k; if(Q[r][p]==0||!std::isfinite(Q[r][p])){sing=true;break;} for(int j=0;j<6;j++) std::swap(Q[p][j],Q[r][j]); double t=1/Q[p][p]; for(int j=0;j<6;j++) Q[p][j]*=t; for(int k=0;k<3;k++) if(k!=p){ t=Q[k][p]; for(int j=0;j<6;j++) Q[k][j]-=t*Q[p][j]; } }
        if(!sing){ I xm[6]; for(int i=0;i<6;i++) xm[i]=I(dn(b.l[i]-m[i]),up(b.h[i]-m[i]));
          for(int k=3;k<K0;k++){ if(!use[k]||(ctrl==3&&k!=4)||(ctrl==4&&k==4)) continue; double lm[3]; for(int j=0;j<3;j++){ lm[j]=0; for(int p=0;p<3;p++) lm[j]+=mid(f[k]->d[q[p]])*Q[p][3+j]; if(!std::isfinite(lm[j])) lm[j]=0; } I r=*fc[k]; for(int j=0;j<3;j++) r=r-I(lm[j])* *fc[j]; for(int i=0;i<6;i++){ I d=f[k]->d[i]; for(int j=0;j<3;j++) d=d-I(lm[j])*f[j]->d[i]; r=r+d*xm[i]; } if(k<8){ if(r.h<0) return 1+k; } else if(ctrl==2){ if(r.h<0) return 9; } else if(r.l>0) return 9; }
          for(int p=0;p<3;p++){ int i0=q[p]; I r(0.); for(int j=0;j<3;j++) r=r+I(Q[p][3+j])* *fc[j]; I dp(0.); for(int i=0;i<6;i++){ I d(0.); for(int j=0;j<3;j++) d=d+I(Q[p][3+j])*f[j]->d[i]; if(i==i0) dp=d; else r=r+d*xm[i]; } if(dp.l>0||dp.h<0){ I nx=-(r/dp); if(!fin(nx)) continue; double l=dn(m[i0]+nx.l),h=up(m[i0]+nx.h); if(l>b.h[i0]||h<b.l[i0]) return 12; double ol=b.l[i0],oh=b.h[i0]; b.l[i0]=std::max(ol,l); b.h[i0]=std::min(oh,h); if(b.h[i0]-b.l[i0]<.7*(oh-ol)) shr=true; xm[i0]=I(dn(b.l[i0]-m[i0]),up(b.h[i0]-m[i0])); } } } } }
    if(!shr||rep==3){ sv=-1; double bst=0; for(int i=0;i<6;i++){ double t=sm[i]*(b.h[i]-b.l[i])/(w[i]>0?w[i]:1); if(std::isfinite(t)&&t>bst){bst=t;sv=i;} } if(sv<0||(!allok&&b.d%2==0)||b.d%6==5) sv=widest(b); if(b.h[5]-b.l[5]>1+.5*std::min(std::fabs(b.l[5]),std::fabs(b.h[5]))) sv=5; else { int k=widest(b); Rg r=range(ch); if(k!=5&&(b.h[k]-b.l[k])/(r.h[k]-r.l[k])>1./20) sv=k; }  /* follow D */ if(false){ } return -1; }
  } return -1; }
static double LIMIT=1e18; static bool overtime(){ return double(clock())/CLOCKS_PER_SEC>LIMIT; }
static long run(Box b0,long cap,std::vector<Box>&left,double wmin){ std::vector<Box> st; st.push_back(b0); long n=0; while(!st.empty()){ if(n>=cap||((n&1023)==1023&&overtime())){ for(auto&b:st) left.push_back(b); return n; } Box b=st.back(); st.pop_back(); n++; int sv=0; int r=test(b,sv); if(r>=0){ cnt[r]++; continue; } double wm=0; for(int i=0;i<6;i++) wm=std::max(wm,b.h[i]-b.l[i]); if(wm<wmin||b.h[sv]-b.l[sv]<1e-13){ left.push_back(b); continue; } double c=.5*(b.l[sv]+b.h[sv]); b.d++; Box b2=b; b.h[sv]=c; b2.l[sv]=c; st.push_back(b); st.push_back(b2); } return n; }

static int points(int c,long cap){ ctrl=c; if(c==5) CF=4.2; double x[11]; long n=0,op=0; while(scanf("%lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf",x,x+1,x+2,x+3,x+4,x+5,x+6,x+7,x+8,x+9,x+10)==11){ ch=(int)x[0]; sC=x[1]; s2=x[2]; ee=x[3]; Rg r=range(ch); Box b; for(int i=0;i<6;i++){ double h=x[10]*(1+std::fabs(x[4+i])); b.l[i]=std::max(r.l[i],x[4+i]-h); b.h[i]=std::min(r.h[i],x[4+i]+h); } std::vector<Box> L; run(b,cap,L,1e-9); n++; if(!L.empty()) op++; }
  printf("RESULT points mode %d: %ld boxes, open %ld\n",c,n,op); return 0; }
static int arith(){ std::mt19937_64 g(5); std::uniform_real_distribution<double> U(-3,3); long bad=0,n=0; typedef long double Q; // enclosures against 80-bit arithmetic (x86)
  auto in=[&](const I&a,Q v){ n++; if(!(a.l<=v&&v<=a.h)) bad++; };
  for(int t=0;t<2000000;t++){ double a=U(g)*std::pow(10.,U(g)),b=U(g)*std::pow(10.,U(g)); I x(a),y(b); in(x+y,(Q)a+b); in(x-y,(Q)a-b); in(x*y,(Q)a*b); in(x/y,(Q)a/b); in(sq(x),(Q)a*a); in(isq(I(std::fabs(a))),sqrtl(std::fabs((Q)a))); double p=U(g),q=p+.1*std::fabs(U(g)); in(icos(p,q),cosl(p)); in(icos(p,q),cosl(q)); in(isin(p,q),sinl(.5L*((Q)p+q))); }
  for(int t=0;t<200000;t++){ I w[2]; Q z[2]; for(int i=0;i<2;i++){ double a=U(g),h=.1*std::fabs(U(g)); w[i]=I(a-h,a+h); z[i]=a+h*.33L; } I r=(w[0]*w[1]+sq(w[0]))*w[1]-w[0]; Q v=(z[0]*z[1]+z[0]*z[0])*z[1]-z[0]; in(r,v); }
  printf("RESULT arithmetic %s: %ld enclosures, %ld wrong\n",bad?"OPEN":"PASSED",n,bad); return bad?1:0; }
static void piece(Box&b,int i){ for(int k=0;k<6;k++){ double c=.5*(b.l[k]+b.h[k]); if((i>>k)&1) b.l[k]=c; else b.h[k]=c; } }   // one of the 64 halves in all six variables
struct Line{int c,z,G; double p,q,e,d;};
static std::vector<Line> lines(const char*n){ std::vector<Line> L; Line l; FILE*f=fopen(n,"r"); if(!f) return L; while(fscanf(f,"%d %lf %lf %lf %d %lf %d",&l.c,&l.p,&l.q,&l.e,&l.z,&l.d,&l.G)==7) L.push_back(l); fclose(f); return L; }
static Box cell(const Line&l,long t){ ch=l.c; sC=l.p; s2=l.q; ee=l.e; zi=l.z; s3=l.d; Rg r=range(ch); Box b; int G=l.G; for(int i=0;i<6;i++){ int j=t%G; t/=G; b.l[i]=j==0?r.l[i]:r.l[i]+(r.h[i]-r.l[i])*j/G; b.h[i]=j==G-1?r.h[i]:r.l[i]+(r.h[i]-r.l[i])*(j+1)/G; } return b; }
static double now(){ return double(clock())/CLOCKS_PER_SEC; }
int main(int ac,char**av){ std::string M=ac>1?av[1]:""; if(M=="arith") return arith(); if(M=="points"&&ac>3) return points(atoi(av[2]),atol(av[3]));
  if(M=="share"&&ac>6){ long I0=atol(av[2]),M0=atol(av[3]); std::vector<Line> L=lines(av[4]); double each=atof(av[5]),all=atof(av[6]); long Tc=0,To=0,Tb=0; if(L.empty()||M0<1) return 2; // pass 1: a limit for every cell; what is not closed is written as TODO
    for(size_t k=0;k<L.size();k++){ long tot=1; for(int i=0;i<6;i++) tot*=L[k].G; long nc=0,no=0,nb=0;
      for(long t=0;t<tot;t++){ if((unsigned long)((t*2654435761UL+(k+1)*40503UL)%4294967296UL)*(unsigned long)M0/4294967296UL!=(unsigned long)I0) continue; nc++; bool ok=false; if(now()<all){ LIMIT=std::min(all,now()+each); std::vector<Box> R_; nb+=run(cell(L[k],t),400000000L,R_,1e-9); ok=R_.empty(); } if(!ok){ no++; printf("TODO %zu %ld\n",k+1,t); } }
      printf("LINE %zu %d %g %g %g %d %g %d cells %ld todo %ld boxes %ld\n",k+1,L[k].c,L[k].p,L[k].q,L[k].e,L[k].z,L[k].d,L[k].G,nc,no,nb); fflush(stdout); Tc+=nc; To+=no; Tb+=nb; }
    printf("RESULT share %ld of %ld DONE: %zu lines, %ld cells, %ld todo, %ld boxes, %.0f s\n",I0,M0,L.size(),Tc,To,Tb,now()); return 0; }
  if(M=="pieces"&&ac>6){ long I0=atol(av[2]),M0=atol(av[3]); std::vector<Line> L=lines(av[4]); double all=atof(av[6]); FILE*f=fopen(av[5],"r"); if(!f||L.empty()||M0<1) return 2; long k,t,n=0,np=0,no=0,Tb=0; // pass 2: every TODO cell in 64 fixed pieces
    while(fscanf(f,"%ld %ld",&k,&t)==2) for(int i=0;i<64;i++,n++){ if(n%M0!=I0) continue; np++; Box b=cell(L.at(k-1),t); piece(b,i); std::vector<Box> R_; long nb=0; bool ok=false; if(now()<all){ LIMIT=all; nb=run(b,4000000000L,R_,1e-9); ok=R_.empty(); } Tb+=nb; if(!ok) no++; printf("%s %ld %ld %d boxes %ld\n",ok?"PIECE":"OPEN",k,t,i,nb); fflush(stdout); }
    printf("RESULT pieces %ld of %ld %s: %ld pieces, %ld open, %ld boxes, %.0f s\n",I0,M0,no?"OPEN":"PASSED",np,no,Tb,now()); return no?1:0; }
  printf("usage: cover arith | points MODE CAP < file | share I M LIST SECONDS_CELL SECONDS_ALL | pieces I M LIST TODO SECONDS_ALL\n"); return 2; }
