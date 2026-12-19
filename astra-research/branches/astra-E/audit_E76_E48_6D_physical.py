"""Independent exact coefficient replay of the saved 6D-flag compound witness."""
from pathlib import Path
from itertools import product,permutations,accumulate
from fractions import Fraction as F
from collections import defaultdict
from math import gcd,lcm
from sympy import Matrix
import gzip,json,hashlib
from E48_outer_flag_gauges import read as outer_read
from merge_weighted_pairs_exact import load,read,norm
p=Path(__file__).resolve().parent
def run():
 name='25x58x92_m63018_Q_E48-gauged-outer';J=json.load(open(p/(name+'-certificate.json')))
 S=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'))[14];Q=S['source']['shape'];assert Q==[3,3,6]and J['permutation']==[0,1,2]
 db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'];m=next(r for r in db if r.get('file')==S['source']['file']);X=outer_read(Q,m)
 P0=J['partitions'];D=tuple(J['shape']);O=[list(accumulate((0,*x)))for x in P0];gauges=[]
 for j,V in enumerate(P0):
    r=sum(x>min(V)for x in V);G=S['flags'][j][r][J['flags'][j]][1]
    gauges.append(Matrix(G)if G else Matrix.eye(Q[j]))
 G0=[G.inv()for G in gauges];V=[]
 for W in X:
    U=[G0[j]*W[j]*gauges[(j+1)%3]for j in range(3)]
    factors=[];den=1
    for A in U:
       K=[(i,j,F(str(A[i,j])))for i,j in product(range(A.rows),range(A.cols))if A[i,j]]
       d=lcm(*(x.denominator for i,j,x in K));den*=d;factors.append([(i,j,int(x*d))for i,j,x in K])
    V.append((F(1,den),factors))
 W=defaultdict(F)
 for w,U in V:
    for (a,b,c) in product(*U):W[a[:2],b[:2],c[:2]]+=w*a[2]*b[2]*c[2]
 assert {t:v for t,v in W.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,Q))}
 with gzip.open(p/(name+'.txt.gz'),'rt')as f:
    h,N=load(f);assert h==D and N==J['rank'];count=0;dropped=0;R=[]
    for j,(w,U) in enumerate(V):
       P=tuple(min(max(P0[k][i]for i,j0,x in U[k]),max(P0[k][j0]for i,j0,x in U[k-1]))for k in range(3))
       leaf=J['leaves'][j];assert P==tuple(leaf['effective_shape']);M=[]
       for k in range(3):
          h=(k+1)%3
          M.append([[( (O[k][i]+a)*D[h]+O[h][j0]+b,v)for i,j0,v in U[k]if a<P0[k][i]and b<P0[h][j0]]for a,b in product(range(P[k]),range(P[h]))])
       f0=p.parent/leaf['source']
       with gzip.open(f0,'rt')as s:
          Z0,r=load(s);per=next(q for q in permutations(range(3))if tuple(Z0[k]for k in q)==P)
          a0,count0=0,count
          for line in s:
             v,E=read(line);a0+=1;weight=w*v;An=[]
             for k in range(3):
                j0,h0=per[k],per[(k+1)%3]
                if (j0+1)%3==h0:W=E[j0]
                else:W=[((i%Z0[j0])*Z0[h0]+i//Z0[j0],c)for i,c in E[h0]]
                E0=tuple(sorted((out,c*u)for i,c in W for out,u in M[k][i]))
                if not E0:break
                assert len(E0)==len({i for i,c in E0});Q0,q=norm(E0);weight*=q;An.append(Q0)
             if len(An)!=3:dropped+=1;continue
             row=f.readline();assert row;W1,E1=read(row);assert E1==tuple(An)and W1==weight,(count,j)
             count+=1
          assert a0==r and count-count0==leaf['active']
       R.append(dict(shape=P,checked=count-count0,source=leaf['source']));print(j,P,count,flush=True)
    assert not f.read()
 assert count==N and count+dropped==J['count_upper']
 X=hashlib.sha256()
 with gzip.open(p/(name+'.txt.gz'),'rb')as f:
    while (a:=f.read(1<<20)):X.update(a)
 assert X.hexdigest()==J['sha256_uncompressed']
 O=dict(shape=D,checks=count,zeros=dropped,outer_eq=54,hash=X.hexdigest(),leaves=R)
 (p/'E76-E48-6D-witness-independent-physical-replay.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='leaves'},flush=True)
if __name__=='__main__':run()
