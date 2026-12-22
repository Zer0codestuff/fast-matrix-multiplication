"""Try forced character pins from rank-seven commutators of (C/L)+dLL."""
from pathlib import Path
import itertools as it,json,random,math,collections as co
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
p=1009
def mr(A):
 return nmod_mat([[int(z.p)*pow(int(z.q),-1,p)%p for z in r]for r in A.tolist()],p)
def kshape(Z,h,M,d,shape):
 w=len(M);a,b=(h+1)%3,(h+2)%3
 P=list(it.combinations(range(w),d));Q=list(it.combinations(range(w),d+1))
 I={(u,j):i for i,(u,j)in enumerate(it.product(Q,range(shape[b])))}
 J={(u,k):i for i,(u,k)in enumerate(it.product(P,range(shape[a])))}
 W=[[(u,q,(-1)**sum(x<q for x in u),tuple(sorted((*u,q))))for q in range(w)if q not in u]for u in P]
 R=[[0]*len(J)for _ in I]
 for k,v in Z.items():
    i,j,l=k[h],k[a],k[b]
    for chain in W:
        for u,q,s,out in chain:
            if M[q][i]:R[I[out,l]][J[u,j]]+=s*v*M[q][i]
 return nmod_mat([[x%p for x in r]for r in R],p).rank()
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(7410290)
 dirs=[[0,1,-1,-1,0,0,0,1],[0,0,-1,1,1,1,0,0],[-1,1,0,0,1,0,1,0]];L=sp.eye(9)[:,8]
 R=[]
 for rec in json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text()):
  h=rec['axis'];ax=[h,(h+1)%3,(h+2)%3];ref=rec['source']['reference']
  M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(8)]
  N=sum((z*m for z,m in zip(ref,M)),sp.zeros(9))
  B=sp.Matrix(rec['flags_basis']).applyfunc(sp.Rational)
  E=B.inv()*L*L.T*N.inv()*B;small={i for i in range(9)if any(E[i,j]for j in range(9))}
  Q=[B.inv()*W*N.inv()*B for W in M]
  Rbig=set(rec['rows'])-small;Sbig=set(rec['cols'])-small
  RTR=sorted(set(range(9))-Rbig-small);CTS=sorted(set(range(9))-Sbig-small)
  assert len(RTR)==len(CTS)==2
  for s in (1,2,-1):
    Z=[q+s*d*E for q,d in zip(Q,dirs[h])]
    assert all(not A[i,j]for A in Z for i,j in it.product(range(9),repeat=2)if (i in small)!=(j in small))
    zs=[mr(m)for m in Z]
    for _ in range(20):
       def con():return sum((rr.randrange(p)*B for B in zs),nmod_mat(9,9,p))
       n=con()
       if not n.det():continue
       G=n.inv();X=con()*G;Y=con()*G
       if (X*Y-Y*X).rank()==7:break
    else: raise RuntimeError('no rank7 sample')
    for lr,ii in [('left',RTR),('right',CTS)]:
       C=sp.Matrix([[a[i,i]for a in Z]for i in ii]);assert C.rank()==2
       P=sp.Matrix.hstack(*C.nullspace()).T;assert P.shape==(6,8)
       W=[sum((z*m for z,m in zip(f,Z)),sp.zeros(9))for f in P.tolist()]
       I=[i for i in range(9)if any(any(A[i,j]for j in range(9))for A in W)]
       J=[j for j in range(9)if any(any(A[i,j]for i in range(9))for A in W)]
       shape=[6,len(I),len(J)]
       coeff={(k,i,j):int(v.p)*pow(int(v.q),-1,p)%p for k,A in enumerate(W)for i,u in enumerate(I)for j,w in enumerate(J)if (v:=A[u,w])}
       best=None;trials=0
       for hd in range(3):
        for n in (3,4,5,6,7):
          if n>shape[hd]:continue
          for d in ([(n-1)//2]if n%2 else [n//2-1,n//2]):
             atom=math.comb(n-1,d);a,b=(hd+1)%3,(hd+2)%3
             if min(shape[a]*math.comb(n,d),shape[b]*math.comb(n,d+1))<=11*atom:continue
             for tr in range(32):
                P0=[[rr.randrange(p)for _ in range(shape[hd])]for _ in range(n)]
                rank=kshape(coeff,hd,P0,d,shape);trials+=1
                if best is None or rank*best['atom']>best['rank']*atom:best=dict(hd=hd,n=n,d=d,rank=rank,atom=atom,projection=P0)
                if rank>11*atom:break
       print(h,s,lr,shape,'trials',trials,'best',[(k,v)for k,v in best.items()if k!='projection']if best else None,flush=True)
       R.append(dict(h=h,s=s,side=lr,characters=[[str(z)for z in r]for r in C.tolist()],shape=shape,trials=trials,best=best))
 with Path('FMM-A1591-exceptional-infinity-character-pin-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
