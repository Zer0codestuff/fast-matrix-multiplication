"""Order-seven compressed commutator pilot on a further ray of a double L quotient."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(631506)
 rec=json.loads(Path('FMM-A1628-double-L-exact-global-commutator-flag.json').read_text())
 R=[]
 for J in rec:
  h=J['h'];a,b=(h+1)%3,(h+2)%3;n=8
  M=[nmod_mat([[int(H.get(tuple((idx if r==h else i if r==a else j)for r in range(3)),0))%p for j in range(n)]for i in range(n)],p)for idx in range(9)]
  def con(f):return sum((a*m for a,m in zip(f,M)),nmod_mat(n,n,p))
  N=con(J['f']);G=N.inv();Z=[m*G for m in M]
  for side in ('left','right'):
    W=Z if side=='left' else [m.transpose()for m in Z]
    # Two fixed missing image coordinates.
    E=J[side]['basis'];ell=[[int(sp.Rational(z).p)*pow(int(sp.Rational(z).q),-1,p)%p for z in v]for v in zip(*E)]
    def Q(w):
       k=next(i for i,v in enumerate(w)if v)
       return nmod_mat([[int(i==j) if j!=k else -w[i]*pow(w[k],-1,p)%p for j in range(8)]for i in range(8)if i!=k],p)
    def rng():return [rr.randrange(-2,3)for _ in range(8)]
    def at(v,w):return sum((a*m for a,m in zip(v,w)),nmod_mat(8,8,p))
    P0=[];hist=co.Counter();witness=[]
    for q in range(100):
       r=rng()
       if q>=20:
          k=q%2;l=ell[k];j=next(i for i,z in enumerate(l)if z);r[j]=(r[j]-sum(a*b for a,b in zip(l,r))*pow(l[j],-1,p))%p
       if not any(r):continue
       hit=None;L=Q(r)
       for _ in range(20):
          e=rng()
          if not any(e)or not sum(x*y for x,y in zip(e,r))%p:continue
          T=Q(e).transpose();J0=(L*T);assert J0.det()
          N1=J0.inv()
          z0,z1=[[rr.randint(-2,2)for _ in range(9)]for _ in range(2)]
          A,B=[L*at(x,W)*T*N1 for x in (z0,z1)]
          if (A*B-B*A).rank()==7:
             hit=dict(ray=r,complement=e,u=z0,v=z1);break
       z=tuple(sum(a*b for a,b in zip(l,r))%p==0 for l in ell)
       hist[z,hit is not None]+=1
       if hit and len(witness)<3:witness.append(hit)
       if not hit:P0.append(r)
    print(h,side,dict(hist),flush=True)
    R.append(dict(h=h,side=side,f=J['f'],flag=ell,hist=[[list(z),k,v]for (z,k),v in hist.items()],witnesses=witness,not_excluded=P0))
 with Path('FMM-A1645-double-quotient-third-ray-pilot.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
