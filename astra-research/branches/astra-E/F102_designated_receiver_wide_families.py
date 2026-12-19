"""Finite cap96 price comparison of exact rank-two channel-transfer charts."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import numpy as np
import sys,json,time,subprocess
p=Path(__file__).parent;D=p.parent/'astra-D'
def run(cap,path):
 t0=time.time();S=json.loads(Path(path).read_text());K=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)];P=dict(zip(K,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));A={k:v for k,v in P.items()if k[-1]<=cap};
 for U in json.loads((p/'F48-TRANSFERRED-RANK-PROFILE-PORTFOLIO-cap96.json').read_text())['results']:
    h=tuple(U['shape']);A[h]=min(A[h],U['rank']);
 for s,n in [((46,57,86),97114),((46,57,84),96023),((46,82,92),140713),((49,84,96),153610),((32,57,64),52500),((32,48,58),41260)]:
    if s[-1]<=cap:A[s]=min(A[s],n)
 def extension(A):
    z=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items());J=subprocess.check_output([D/'audit_E_close.run',str(cap),'pad','allranks'],input=z,text=True);return {tuple(t[:3]):t[3]for t in json.loads(J)}
 def canon(x):return tuple(sorted(Counter(x).items()))
 def label(s):
    v=[len(g)for g in s['group_tags']];u=s['move'];return tuple(s['shape']),len(s['cut']),canon(zip(v,u['before'],strict=True)),canon(zip(v,u['after'],strict=True));
 J={label(s):i for i,s in enumerate(S['wins'])};chart=defaultdict(list)
 for (Q,r,B,U),i in J.items():chart[Q,r].append((i,B,U))
 print('exact witnesses',len(S['wins']),'distinct pricing charts',len(J),len(chart),flush=True);B=A.copy();R={};num=0
 P0=np.full((cap+1,cap+1,cap+1),10**12,dtype=np.int64)
 from itertools import permutations
 for k,x in A.items():
   for h in set(permutations(k)):P0[h]=P[k]
 for (Q,r),G in chart.items():
    p0,p1,p2=Q;uv=sorted({x for _,B0,B1 in G for B in (B0,B1)for x,n in B});u={w:i for i,w in enumerate(uv)};K0=np.zeros((len(G),len(uv)),dtype=np.int64);K1=K0.copy();
    for i,(_,B0,B1)in enumerate(G):
       for w,n in B0:K0[i,u[w]]=n
       for w,n in B1:K1[i,u[w]]=n
    for a,b in product(range(1,cap//p0+1),range(1,cap//p1+1)):
      H=[(c,q)for c in range(1,cap//p2+1)for q in range(1,(cap-p2*c)//r+1)if max(s*c+q*t for s,t in uv)<=cap]
      if not H:continue
      I=np.array([[P0[a,b,s*c+q*t]for c,q in H]for s,t in uv],dtype=np.int64);U=K0@I;V=K1@I;j0=U.argmin(axis=0);j1=V.argmin(axis=0);num+=len(H)*len(G)
      for j,(c,q)in enumerate(H):
         raw_shape=(p0*a,p1*b,p2*c+r*q);shape=tuple(sorted(raw_shape));old=int(U[j0[j],j]);new=int(V[j1[j],j]);B[shape]=min(B[shape],old)
         if shape not in R or new<R[shape]['rank']:
            h=G[j1[j]][0];R[shape]=dict(shape=shape,oriented=raw_shape,rank=new,prior_same_chart=int(U[j1[j],j]),prior_no_transfer_same_palette=old,params=(a,b,c,q),source=S['wins'][h]['source'],fixture_index=h)
 B=extension(B);U=B.copy();W=[]
 for g,v in R.items():
    if v['rank']<B[g]:W.append(dict(v,prior=B[g],gain=B[g]-v['rank']));U[g]=v['rank']
 T=extension(U);out=dict(cap=cap,charts=len(J),priced=num,shapes=len(R),direct=len(W),closed=sum(T[k]<x for k,x in B.items()),scope='exact low/full C lanes plus independently certified exceptional transfers in each high band, uniform A/B axes, ordinary closure of same pre-move palettes and known prior',results=sorted(W,key=lambda z:-z['gain']),secs=time.time()-t0);(p/f'F102-DESIGNATED-RECEIVER-WIDE-FAMILY-cap{cap}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='results'},out['results'][:6],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
