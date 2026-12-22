"""One held-axis pencil: all rational directions except an exact finite list of slices."""
import sympy as sp,random,json,time
from pathlib import Path
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(74102955);X=sp.symbols('p q r');lam=sp.symbols('z')
 B=json.loads(Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').read_text())
 D=json.loads(Path('FMM-A1612-boundary-plane-family-scan-result.json').read_text())
 R=[]
 for rec in B:
    h=rec['axis']
    if h!=0:continue
    ax=[h,(h+1)%3,(h+2)%3];d=rec;r=next(z['r']for z in D if z['axis']==h)
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(9)]
    L=sp.eye(9)[:,8]
    def mat(f):return sum((z*m for z,m in zip(f,M)),sp.zeros(9))
    G=mat(d['f']).inv();E=L*L.T*G;A=mat(d['u'])*G;B0=mat(d['v'])*G;B1=mat(r)*G
    def coeff(B2,w):
         C=mat(w)*G
         N=sum((a*W for a,W in zip(X,[A*B2-B2*A,B2*C-C*B2,C*A-A*C])),sp.zeros(9))
         J=X[1]*(B2*E-E*B2)+X[2]*(E*A-A*E)
         K=N.extract(d['rows'],d['cols']);J0=J.extract(d['rows'],d['cols'])
         Z0=K.det(method='domain-ge')
         if Z0:return None
         R0=(K+J0).det(method='domain-ge');R1=(K-J0).det(method='domain-ge')
         if R0+R1:return None
         return R0
    def factors(F,multiple):
         if not F:return None
         fac=sp.factor_list(F,*((*X,lam)if multiple else X))[1]
         F5=[P for P,e in fac if e==1 and sp.Poly(P,*X).total_degree()==5]
         return F5[0]if len(F5)==1 else None
    def bad(F5,multiple):
         p,q,r=X
         cf=sp.Poly(F5,p)
         if cf.degree()!=2:return None
         cs=[sp.Poly(a.subs(r,1),q)for a in cf.all_coeffs()]
         prim=sp.gcd(cs[0],sp.gcd(cs[1],cs[2]))
         if not multiple:
             if prim.degree()!=0 or not cf.LC().subs({r:0,q:1}):return None
             d=sp.Poly(sp.discriminant(F5.subs(r,1),p),q)
             vals=sp.factor_list(d.as_expr(),q)[1]
             if not any(z%2 for _,z in vals):return None
             return True
         disc=sp.Poly(sp.discriminant(F5.subs(r,1),p),q)
         fdisc=sp.Poly(sp.discriminant(disc.as_expr(),q)*disc.LC(),lam)
         g0=sp.Poly(sp.resultant(cs[0],cs[2],q)*cf.LC().subs({r:0,q:1}),lam)
         g1=sp.Poly(sp.resultant(cs[0],cs[1],q)*cf.LC().subs({r:0,q:1}),lam)
         g=g0.gcd(g1)
         K=fdisc*g
         return K if K else None
    bad_roots=set();ws=[];bases=[]
    for j,w0 in enumerate(d['witnesses']):
        w=w0['w'];nodes=(0,1,-1,2,-2,3,-3,4,-4)
        vals=[coeff(B0+z*B1,w)for z in nodes]
        assert all(z is not None for z in vals)
        F=sp.interpolate(list(zip(nodes,vals)),lam)
        F5=factors(F,True);assert F5 is not None
        K=bad(F5,True);assert K is not None
        b0=sp.polys.polytools.ground_roots(K);bad_roots.update(b0);ws.append(w)
        bases.append(dict(w=w,deg=K.degree(),roots=list(map(str,b0)),quintic=str(F5)))
        print(j,K.degree(),'roots',len(b0),'union',len(bad_roots),flush=True)
    ref=lambda z:[x+z*y for x,y in zip(d['v'],r)] if z is not None else r
    M0=sp.Matrix([d['f'],d['u'],ref(lam),*ws])
    det=sp.Poly(M0.det(),lam);assert det
    bad_roots.update(sp.polys.polytools.ground_roots(det))
    print('union total',len(bad_roots),'basis determinant',det.as_expr(),flush=True)
    checks=[];deadline=time.monotonic()+80
    for z in [None]+sorted(bad_roots,key=lambda x:(abs(x),x)):
      if time.monotonic()>deadline:break
      B2=B1 if z is None else B0+z*B1
      bank=sp.Matrix([d['f'],d['u'],ref(z)]);g=[]
      ww=iter(ws+[[rr.randint(-2,2)for _ in range(8)]+[1]for _ in range(13)])
      for w in ww:
        if bank.col_join(sp.Matrix([w])).rank()==bank.rank():continue
        F=coeff(B2,w);F5=factors(F,False)
        if F5 is None or bad(F5,False)is None:continue
        bank=bank.col_join(sp.Matrix([w]));g.append(w)
        if bank.rank()==9:break
      print('exception',z,'rank',bank.rank(),flush=True)
      checks.append(dict(z=str(z),rank=bank.rank(),witnesses=g))
    R.append(dict(axis=h,r=r,base_pencils=bases,finite_bad_candidates=list(map(str,sorted(bad_roots))),checks=checks,basis_determinant=str(det.as_expr())))
 with Path('FMM-A1613-rational-seven-plane-family-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
