"""Find full cubic-span certificates in A1660/A1661 nested rank-one patches."""
from pathlib import Path
import itertools as it,json,random,sys
import sympy as sp
from flint import nmod_mat as Mat,nmod_mpoly_ctx
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def get(mode,i,j):
 if mode==0:
    d=json.loads(Path('FMM-A1650-two-hyperplanes-reserved-core.json').read_text())[i]
    R=json.loads(Path('FMM-A1660-double-reserved-rankone-correction-inventory.json').read_text())[i]
    H={(u,v,w):sp.Rational(z)for u,v,w,z in d['tensor']}
    M=[sp.Matrix(7,8,lambda v,w:H.get((u,v,w),0))for u in range(6)]
    phi=R['rankones'][j];r=8
 elif mode==1:
    d=json.loads(Path('FMM-A1661-reserve-second-pair-core.json').read_text())[i]
    S=next(w for w in d['choices']if w['shape']==[4,6,5])
    M=[sp.Matrix(A).applyfunc(sp.Rational)for A in S['slices']]
    phi=next(list(v)for v in it.product(range(-1,2),repeat=4)
       if any(v) and next(t for t in v if t)>0 and sum((a*m for a,m in zip(v,M)),sp.zeros(6,5)).rank()==1)
    r=6
 else:
    d=json.loads(Path('FMM-A1664-ranktwo-correction-kill-to-one.json').read_text())[i]['corrections'][j]
    M=[sp.Matrix(A).applyfunc(sp.Rational)for A in d['slices']];phi=d['phi'];r=8
 return M,phi,r
def affine(phi):
 h=len(phi);B0=sp.Matrix([phi]);S,P=B0.gauss_jordan_solve(sp.Matrix([1]));b=S.subs({x:0 for x in P})
 return sp.Matrix.hstack(b,*B0.nullspace())
def mons(d,z):
 return [tuple(t.count(j)for j in range(z))for k in range(d+1)for t in it.combinations_with_replacement(range(z),k)]
def main(mode,i,j):
 ms,phi,bound=get(mode,i,j);rr=random.Random(6319940+mode*123+i*11+j);h0=len(ms)
 nr,nc=ms[0].shape
 def rv(Q):return int(Q.p)*pow(int(Q.q),-1,p)%p
 A=[Mat([[rv(sp.Rational(z))for z in row]for row in W.tolist()],p)for W in ms]
 def rng(q):return [rr.randint(-2,2)for _ in range(q)]
 def at(v,W,m,n):return sum((a*m for a,m in zip(v,W)),Mat(m,n,p))
 n=max(at(rng(h0),A,nr,nc).rank()for _ in range(20))
 k=2*(bound-n)+1
 print(mode,i,j,'square',n,'minor',k,flush=True)
 assert 3<=k<=n
 U0=affine(phi);U=[[rv(z)for z in row]for row in U0.tolist()]
 C3=nmod_mpoly_ctx.get(('F','X','Y'),p);F,X1,Y=C3.gens()
 C6=nmod_mpoly_ctx.get(tuple('v'+str(j)for j in range(h0-1)),p);Z=C6.gens()
 mon=mons(3,h0-1);m0=len(mon)
 def vec(f):return [sum(a*r for a,r in zip(f,u))%p for u in zip(*U)]
 def pol(f):
    x=vec(f);return x[0]+sum(a*v for a,v in zip(x[1:],Z))
 def rank_rows(A):return Mat(A,p).rank()if A else 0
 records=[];bank=[];charts=[]
 for tr in range(20):
    for _ in range(10):
       f=rng(h0);N=at(f,A,nr,nc);cs=piv(N)
       if len(cs)==n:break
    else:continue
    rs=piv(Mat([[int(N[i,j])for i in range(nr)]for j in cs],p))
    if len(rs)!=n:continue
    P0=[[int(j==k) if j in rs else rr.randint(-3,3)for j in range(nr)]for k in rs]
    Q0=[[int(j==k) if j in cs else rr.randint(-3,3)for k in cs]for j in range(nc)]
    Pm,Qm=Mat(P0,p),Mat(Q0,p);M=[Pm*A*Qm for A in A];T=at(phi,M,n,n)
    fs=[f for f in (rng(h0)for _ in range(14))if at(f,M,n,n).det()]
    if not fs:continue
    charts.append(dict(P=P0,Q=Q0,fs=fs))
    for f in fs[:4]:
       G=at(f,M,n,n).inv();W=T*G;h1=sum(int(W[j,j])for j in range(n))%p
       div=(1-h1*F)**(k-3)
       assert W.rank()<=1
       for _ in range(5):
          u,v=rng(h0),rng(h0);A0=at(u,M,n,n)*G;B0=at(v,M,n,n)*G
          D0=A0*B0-B0*A0;X0=W*B0-B0*W;Y0=A0*W-W*A0;F0=A0*W*B0-B0*W*A0
          W1=[[int(D0[j,k])*(1-h1*F)+int(F0[j,k])*F-int(X0[j,k])*X1-int(Y0[j,k])*Y for k in range(n)]for j in range(n)]
          order=list(it.product(it.combinations(range(n),k),repeat=2));rr.shuffle(order)
          xx,yy,zz=pol(f),pol(u),pol(v)
          for rr0,cc0 in order[:100]:
             num=det([[W1[j][k]for k in cc0]for j in rr0],C3)
             if not num:continue
             Q,rem=divmod(num,div)
             assert not rem and Q.total_degree()<=3
             p0=sum(int(a)*xx**i*yy**j*zz**k for (i,j,k),a in Q.to_dict().items())
             P=p0.to_dict();row=[int(P.get(m,0))for m in mon]
             if rank_rows(bank+[row])==len(bank):continue
             bank.append(row);records.append(dict(chart=len(charts)-1,f=f,u=u,v=v,rs=rr0,cs=cc0))
             if len(bank)==m0:break
          if len(bank)==m0:break
       if len(bank)==m0:break
    print(mode,i,j,tr,'bank',len(bank),'unit',rank_rows(bank+[[1]+[0]*(m0-1)])==len(bank),flush=True)
    if len(bank)==m0:break
 with Path(f'FMM-A1662-nested-rankone-patch-cubic-probe-{mode}-{i}-{j}.json').open('x')as file:
    json.dump(dict(mode=mode,i=i,j=j,phi=phi,square=n,minor=k,cols=mon,affine_mod_basis=U,charts=charts,cert=records,bank=bank),file)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
