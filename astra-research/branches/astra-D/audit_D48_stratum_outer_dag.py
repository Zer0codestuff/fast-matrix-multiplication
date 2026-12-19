"""Matched exact signed-linear compiler on each outer block-map stratum."""
from pathlib import Path
from itertools import product,combinations,pairwise
from fractions import Fraction as F
from collections import Counter,defaultdict
from sympy import Matrix
import sys,json,time
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def compile(rows,dim):
 # Zero, sign and aliases are free. Every explicit nonunit scalar multiply counts 1.
 G=[];V=[{j:F(1)}for j in range(dim)];X={};Y=[]
 def neg(v,s):return {j:a*s for j,a in v.items()}
 def value(k):return neg(V[abs(k)-1],1 if k>0 else -1)
 def join(a,b):
    f=value(a)
    for k,z in value(b).items():f[k]=f.get(k,0)+z
    V.append({k:v for k,v in f.items()if v});G.append(('add',a,b));return len(V)
 for R in rows:
    H=set()
    for j,c in R.items():
       if not c:continue
       z=abs(c);key=(j,z)
       if z==1:k=j+1
       else:
          if key not in X:V.append({j:z});G.append(('scalar',j+1,str(z)));X[key]=len(V)
          k=X[key]
       H.add(k if c>0 else -k)
    Y.append(H)
 def canonical(p):
    x,y=sorted(p,key=abs)
    return ((x,y),1)if x>0 else ((-x,-y),-1)
 while True:
    score=Counter(canonical(p)[0]for R in Y for p in combinations(R,2))
    if not score:break
    b,k=min(((-v,p)for p,v in score.items()))
    if b>-2:break
    m=join(*k)
    for R in Y:
      if k[0]in R and k[1]in R:R.remove(k[0]);R.remove(k[1]);R.add(m)
      elif -k[0]in R and -k[1]in R:R.remove(-k[0]);R.remove(-k[1]);R.add(-m)
 O=[]
 for R in Y:
    if not R:O.append(0);continue
    A=sorted(R,key=lambda k:(abs(k),k));a=A[0]
    for b in A[1:]:a=join(a,b)
    O.append(a)
 for R,k in zip(rows,O,strict=True):assert (value(k)if k else {})==R
 return dict(adds=sum(g[0]=='add'for g in G),scalars=sum(g[0]=='scalar'for g in G),unshared_adds=sum(max(0,len(row)-1)for row in rows),gates=G,outputs=O)

def all_rows(T,P,Q):
 X=[]
 for R in T:
    M=[]
    for j in range(3):
       m=max(P[j][v]for v in range(Q[j])if any(R[j][v,:]))
       n=max(P[j][v]for v in range(Q[j])if any(R[(j-1)%3][:,v]))
       M.append(min(m,n))
    X.append(M)
 for j in range(3):
    k=(j+1)%3;n=Q[j]*Q[k]
    B=[list(pairwise(sorted({0,*P[a]})))for a in (j,k)]
    for (x,y),(u,v)in product(*B):
       R=[]
       for Z,K in zip(T,X,strict=True):
         H={}
         if x<K[j]and u<K[k]:
          for a,b in product(range(Q[j]),range(Q[k])):
            c=Z[j][a,b]
            if x<P[j][a]and u<P[k][b]and c:H[a*Q[k]+b]=F(str(c))
         R.append(H)
       if j==2:
         Z=[{}for _ in range(n)]
         for t,R0 in enumerate(R):
           for x0,a in R0.items():Z[x0][t]=a
         R=Z;n0=len(T)
       else:n0=n
       yield j,((x,y),(u,v)),(y-x)*(v-u),n0,R

def run(goal):
 J=json.loads(Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json').read_text())
 W=next(z for z in J['winners']if z['shape']==list(goal))
 R=json.loads(Path('audit_D47_'+'x'.join(map(str,goal))+'_gauge_transvections_result.json').read_text())
 C=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[W['source_id']]['source'];Q=tuple(C['shape']);assert W['permutation']==[0,1,2]
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 A=read_atom(Q,D[C['file']]);O=[]
 for name,G in [('original',W['axis_gauges']),('transvections',R['gauges'])]:
   P=W['partitions'];U=[Matrix(V)for V in G];I=[V.inv()for V in U]
   T=[tuple(I[j]*V[j]*U[(j+1)%3]for j in range(3))for V in A];S=[]
   for j,rect,area,n,rows in all_rows(T,P,Q):
       J=compile(rows,n)
       S.append(dict(mode=j,rectangle=rect,area=area,inputs=n,rows=[{int(k):str(v)for k,v in x.items()}for x in rows],compiler=J))
   totals=[dict(adds=sum(x['area']*x['compiler']['adds']for x in S if x['mode']==j),scalar_multiplies=sum(x['area']*x['compiler']['scalars']for x in S if x['mode']==j),unshared_adds=sum(x['area']*x['compiler']['unshared_adds']for x in S if x['mode']==j))for j in range(3)]
   O.append(dict(name=name,totals=totals,additions=sum(x['adds']for x in totals),scalar_multiplies=sum(x['scalar_multiplies']for x in totals),strata=S));print({k:v for k,v in O[-1].items()if k!='strata'},flush=True)
 O0=dict(shape=goal,cases=O,scope='Matched outer-only exact compiler; inner leaf DAGs unchanged and not counted. Nonunit scalar maps explicit and counted separately.')
 Path('audit_D48_'+'x'.join(map(str,goal))+'_stratum_outer_dag_result.json').write_text(json.dumps(O0,indent=2)+'\n')
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))))
