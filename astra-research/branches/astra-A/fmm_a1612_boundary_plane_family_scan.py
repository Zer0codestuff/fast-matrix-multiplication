"""Look for a pencil of annihilator subspaces with the same uniform pole obstruction."""
import sympy as sp,random,json
from pathlib import Path
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(74102955);X=sp.symbols('p q r');lam=sp.symbols('z')
 B=json.loads(Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').read_text())
 D=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 R=[]
 for rec in B:
    h=rec['axis'];ax=[h,(h+1)%3,(h+2)%3];d=rec
    D0=D[str(h)][0]['base_direction'];k0=next(i for i in range(8)if D0[i]);assert abs(D0[k0])==1
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(9)]
    L=sp.eye(9)[:,8]
    def mat(f):return sum((z*m for z,m in zip(f,M)),sp.zeros(9))
    G=mat(d['f']).inv();E=L*L.T*G;A=mat(d['u'])*G;B0=mat(d['v'])*G
    j=0
    for _ in range(14):
      r=[rr.randint(-2,2)for i in range(8)]+[0]
      r[k0]-=sum(u*v for u,v in zip(r,D0))*D0[k0]
      if sp.Matrix([d[k]for k in ('f','u','v')]+[r]).rank()!=4:continue
      B1=mat(r)*G;w=d['witnesses'][0]['w'];C=mat(w)*G
      def check(B2,U0=None):
         N=sum((a*W for a,W in zip(X,[A*B2-B2*A,B2*C-C*B2,C*A-A*C])),sp.zeros(9))
         J=X[1]*(B2*E-E*B2)+X[2]*(E*A-A*E)
         K=N.extract(d['rows'],d['cols']);J0=J.extract(d['rows'],d['cols'])
         Z0=K.det(method='domain-ge')
         if Z0:return 'constant'
         R0=(K+J0).det(method='domain-ge');R1=(K-J0).det(method='domain-ge')
         if R0+R1:return 'quadratic'
         if U0 is not None:
            B=U0*L.T*G;J1=(X[1]*(B2*B-B*B2)+X[2]*(B*A-A*B)).extract(d['rows'],d['cols'])
            W0=K+J1
            if (W0+J0).det(method='domain-ge')-(W0-J0).det(method='domain-ge')!=2*R0:return 'mixed'
         return R0
      def skip(s):return isinstance(s,str)
      T=check(B0+B1)
      if skip(T):
         print(h,'bad',T,flush=True)
         continue
      vals=[check(B0+k*B1)for k in (0,1,-1,2,-2,3,-3,4,-4)]
      if any(skip(a)for a in vals):
         print(h,'bad grid',[a for a in vals if skip(a)],flush=True)
         continue
      # Parallel evaluation of a sampled nuisance; arbitrary direction proof later if useful.
      U0=sp.eye(9)[:,3]
      if skip(check(B0+B1,U0)):
         print(h,'bad mixed sample',flush=True)
         continue
      Q=sp.Poly(sp.interpolate(list(zip((0,1,-1,2,-2,3,-3,4,-4),vals)),lam).as_expr(),*X,lam,domain=sp.QQ)
      fac=[(p.total_degree(),e)for p,e in [(sp.Poly(a,*X),e)for a,e in sp.factor_list(Q.as_expr(),*X,lam)[1]]]
      print(h,'pencil factors',fac,r,flush=True)
      R.append(dict(axis=h,r=r,poly=str(Q.as_expr()),factors=fac))
      j+=1
      if j==2:break
 with Path('FMM-A1612-boundary-plane-family-scan-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
