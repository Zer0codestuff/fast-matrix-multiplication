"""Pure small outer tensor cross-group elimination on full and restricted p7 products."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from flint import fmpq_mat
from sympy import eye,Matrix
import sys,json,time
from F33_p7_pencil_atlas import source
from F40_cross_group_rank_substitution import search,actual,replay,rankfactor,sha
p=Path(__file__).parent;D=p.parent/'astra-D'
def run(allCoord=0):
   t0=time.time();dim,f,N,Q,W,_=source();U=fmpq_mat([[N[i][0].entries()[a]/W[i]for i,j in Q]for a in range(8)]);F0=json.loads((p/'F37-P7-PRICE-INDEPENDENT-CHANNEL-ATLAS-r5-step1.json').read_text());F1=json.loads((D/'audit_D61_group_p7_price_independent_result.json').read_text());Q0=[(7,eye(7),'full raw')];
   for z in F1:
      r=z['threshold'];
      for label,t in z['exact_Q_full_frontier']:
         if isinstance(t,dict):G=Matrix(t['M'])
         else:
            i,j,s,u=t;G=eye(7);G[i,j]=s;P=[i for i in range(7)if u>>i&1]+[i for i in range(7)if not u>>i&1];G=G[:,P]
         Q0.append((r,G,('D61',r,label)))
   if allCoord:
      for r in range(1,7):
         for S in combinations(range(7),r):
           J=[*S,*[i for i in range(7)if i not in S]];Q0.append((r,eye(7)[:,J],('coord',r,S)))
   else:
      for r in (1,2):Q0.append((r,eye(7),('coord',r)))
   for i,z in enumerate(F0['profiles']):
      if sum(z['profile'])>34:continue
      Q0.append((5,Matrix(z['G']),('F37',i)))
   U0={};P=[[0,1,2]]*23;outputs=[]
   for r,G,label in Q0:
      M0=actual(G,N,Q,W,r);M=M0.copy();cost=sum(z.rank()for z in M);changes=[];fit=([fmpq_mat(0,4*r)]*23,[fmpq_mat(0,2*r)]*23)
      while True:
         e,_=search(M,U,P,fit,False)
         if e is None:break
         z,V=e;changes.append(z)
         for i,r0 in V:M[i]=r0
      n=sum(z.rank()for z in M);replay(U,M,M0);assert n==cost-sum(z['saving']for z in changes)
      if n<U0.get(r,100):U0[r]=n;print('best',r,label,cost,n,time.time()-t0,flush=True)
      if changes:outputs.append(dict(r=r,basis=label,gauge=[[str(x)for x in b]for b in G.tolist()],old=cost,rank=n,changes=changes,factors=[(sha(A),sha(B))for A,B in map(rankfactor,M)]))
   J=dict(scope='full catalog outer and fixed restricted gauges; exact rank-one shifts across fixed A groups, not a rank lower',cases=len(Q0),source=f,best=U0,positives=len(outputs),seconds=time.time()-t0,results=outputs);(p/f'F45-SCALAR-CUT-TRANSFERS-coord{allCoord}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='results'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
