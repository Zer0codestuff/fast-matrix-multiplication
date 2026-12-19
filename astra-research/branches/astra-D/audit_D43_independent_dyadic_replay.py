"""Read-only independent replay of source-coordinate physical injections for a dyadic 6D gauge."""
from pathlib import Path
from itertools import product,permutations,accumulate
from fractions import Fraction as F
from math import gcd,lcm,prod
from sympy import Matrix
from collections import defaultdict
import json,gzip,hashlib,sys,io
from functools import lru_cache as memo
from audit_D37_hole_tolerant_materialize import phase_outer
from audit_E45_adaptive_physical_replay import header,rec

@memo(None)
def immutable_leaf(path):
    return gzip.decompress(Path(path).read_bytes())

def run(name):
 p=Path(name);J=json.loads(Path(p.name.removesuffix('.txt.gz')+'-certificate.json').read_text())
 D=tuple(J['shape']);N=J['rank'];Q=tuple(J['outer']['shape']);pi=tuple(J['outer_permutation'])
 P=J['partitions'];assert tuple(map(sum,P))==D
 T=phase_outer(J['outer']['file'],Q)
 GG=[None]*3
 for j,a in enumerate(pi):GG[a]=Matrix(J['gauges'][j])
 II=[G.inv()for G in GG];O=[];C=defaultdict(F)
 for t,U in enumerate(T):
   V=[]
   for j in range(3):
     k=(j+1)%3;Z=Matrix([[U[j].get((a,b),0)for b in range(Q[k])]for a in range(Q[j])])
     V.append(II[j]*Z*GG[k])
   H=[]
   for a,b in zip(pi,pi[1:]+pi[:1],strict=True):
     M=V[a]if (a+1)%3==b else V[b].T
     H.append(tuple((i,j,F(str(M[i,j])))for i,j in product(range(M.rows),range(M.cols))if M[i,j]))
   for (a,b,x),(c,d,y),(e,f,z)in product(*H):C[(a,b),(c,d),(e,f)]+=x*y*z
   O.append(H)
 K=tuple(Q[a]for a in pi)
 assert {q:z for q,z in C.items()if z}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,K))}
 off=[list(accumulate((0,*x)))for x in P]
 A={(tuple(u['shape'])):u for u in J['leaf_inventory']}
 Hp=hashlib.sha256();tot=0;rows=[]
 with gzip.open(p,'rb')as f:
   s=f.readline();Hp.update(s);assert header(s)==(D,N)
   for t,U in enumerate(O):
    L=tuple(min(max(P[j][a]for a,b,c in U[j]),max(P[j][b]for a,b,c in U[(j-1)%3]))for j in range(3))
    row=A[tuple(sorted(L))]
    d0=hashlib.sha256();dt=0
    with io.BytesIO(immutable_leaf(Path('D43-public-leaf-cache')/row['file']))as g:
      s=g.readline();d0.update(s);M,r=header(s);rot=next(p for p in permutations(range(3))if tuple(M[a]for a in p)==L)
      assert r==row['exact_material_leaf_rank']
      V=[];D0=1
      for j in range(3):
        k=(j+1)%3;a=rot[j];b=rot[k];go=(a+1)%3==b;stride=M[b]if go else M[a];S={}
        den=lcm(*(x.denominator for _,_,x in U[j]));D0*=den
        for h,z,c in U[j]:
          for i,m in product(range(min(L[j],P[j][h])),range(min(L[k],P[k][z]))):
            prev=i*stride+m if go else m*stride+i
            dst=(off[j][h]+i)*D[k]+off[k][z]+m
            S.setdefault(prev,[]).append((dst,int(den*c)))
        V.append((a if go else b,S))
      for s in g:
        d0.update(s);dt+=1
        w,X=rec(s);w/=D0;Y=[]
        for i,S in V:
          z=sorted((u,c*d)for v,c in X[i]for u,d in S.get(v,()))
          assert z and len({u for u,c in z})==len(z)
          e=gcd(*(a for u,a in z));e=e if z[0][1]>0 else -e
          w*=e;Y.append([(i,c//e)for i,c in z])
        line=f.readline();Hp.update(line);u,U0=rec(line)
        assert u.denominator & (u.denominator-1)==0
        assert w==u and Y==U0,(t,dt)
      assert dt==r and d0.hexdigest()==row['sha256_uncompressed'];tot+=r
    rows.append(dict(term=t,shape=L,checked=dt));print(t,L,dt,tot,flush=True)
   assert not f.read()
 assert tot==N and Hp.hexdigest()==J['sha256_uncompressed']
 O0=dict(shape=D,active=tot,outer_coefficients=prod(Q)**2,all_term_weights_and_factors_checked=tot,all_weights_dyadic=True,sha256_uncompressed=Hp.hexdigest(),groups=rows)
 path='audit_D43_'+'x'.join(map(str,D))+'_independent_termwise_result.json'
 Path(path).write_text(json.dumps(O0,indent=2)+'\n');print({k:v for k,v in O0.items()if k!='groups'},flush=True)
if __name__=='__main__':run(sys.argv[1])
