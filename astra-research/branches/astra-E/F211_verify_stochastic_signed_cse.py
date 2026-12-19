"""Exact replay of multiple signed CSE tie-breaks on the same baseline and deformed source."""
import json,sys,subprocess
from collections import defaultdict
from pathlib import Path
from F175_r45_independent_receiver_atlas import p
from F208_local_GL2_arithmetic_deformations import get
from F206_rational_pencil_arithmetic_optimizer import arith

def trans(A,n):
  C=[[]for _ in range(n)]
  for i,R in enumerate(A):
     for j,x in R:C[j].append((i,x))
  assert all(C);return C
def run(A,n,cap):
  D={};X=[];aliases=[]
  for R in A:
    a=1 if R[0][1]>0 else -1;B=tuple((i,int(a*x))for i,x in R)
    if B not in D:D[B]=len(X);X.append(B)
    aliases.append((D[B],a))
  Y=[f'{n} {len(X)} {cap}']+[str(len(U))+' '+' '.join(str(v)for P in U for v in P)for U in X]
  Z=subprocess.check_output([p/'F211_signed_cse_monte_carlo.run'],input='\n'.join(Y)+'\n',text=True).splitlines()
  origin,best,r,seed=map(int,Z[0].split());R=[tuple(map(int,L.split()))for L in Z[1:1+r]]
  C=[]
  for L in Z[1+r:]:
    z=list(map(int,L.split()));assert z[0]*2+1==len(z);C.append(list(zip(z[1::2],z[2::2],strict=True)))
  assert len(C)==len(X)
  V=[{i:1}for i in range(n)]
  def expand(S):
     Q=defaultdict(int)
     for h,s in S:
        for i,k in V[h].items():Q[i]+=s*k
     return {i:x for i,x in Q.items() if x}
  for i,j,s in R:V.append(expand([(i,1),(j,s)]))
  W=[expand(A)for A in C]
  for L,(i,s) in zip(A,aliases,strict=True):assert dict(L)=={j:x*s for j,x in W[i].items()}
  assert best==r+sum(len(U)-1 for U in C)
  return dict(initial=origin,verified_adds=best,seed=seed,helpers=R,final=C,aliases=aliases,source_inputs=n,source_outputs=len(A))

def main(cap,files):
  out=[]
  for f in files:
    d,T=get(f);A,B,C=zip(*T,strict=True);ad,s,O=arith(A,B,C);assert not any(s);D=[]
    for i,(V,n) in enumerate(zip(O,[d[0]*d[1],d[1]*d[2],len(T)],strict=True)):
       X=run(V,n,cap);Z=run(trans(V,n),len(V),cap);Z.update(transposed=True,direction_verified_adds=Z['verified_adds']+n-len(V));X.update(transposed=False,direction_verified_adds=X['verified_adds'])
       D.append(min([X,Z],key=lambda p:p['direction_verified_adds']));print(f,i,[a['direction_verified_adds']for a in (X,Z)],flush=True)
    out.append(dict(source=f,products=len(T),format=d,verified_additions=sum(q['direction_verified_adds']for q in D),scales=0,steps=D))
    (p/'F211-3x3x9-MATCHED-STOCHASTIC-SIGNED-CSE.json').write_text(json.dumps(out,indent=2)+chr(10));print('verified total',out[-1]['verified_additions'],flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2:])
