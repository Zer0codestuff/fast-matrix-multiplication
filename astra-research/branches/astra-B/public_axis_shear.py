"""Standard-basis rank-48 tensor automorphisms, with all linear conversion costs.

Search elementary shared-axis shears. No change of external matrix basis is
assumed for free: the coordinate substitutions are included, then simplified.
"""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import json,sys
from slp_tools import parse,prune,transpose,fmt,calc,info,tensor_ok,F

files=['sources/201_L.slp','sources/201_R.slp','201-Pt.slp']
Base=[parse(p,16,48) for p in files]

def shifts(axis,i,j,s):
 if axis==0:return [tuple((4*i+k,4*j+k,s) for k in range(4)),(),tuple((4*j+k,4*i+k,-s) for k in range(4))]
 if axis==1:return [tuple((4*k+j,4*k+i,-s) for k in range(4)),tuple((4*i+k,4*j+k,s) for k in range(4)),()]
 assert axis==2
 return [(),tuple((4*k+j,4*k+i,-s) for k in range(4)),tuple((4*k+i,4*k+j,s) for k in range(4))]

def add(a,b,c=1):return tuple(x+c*y for x,y in zip(a,b))
def mul(a,s):return tuple(int(x*s) for x in a)
def neg(a):return tuple(-x for x in a)
def canon(a):return neg(a) if next((x for x in a if x),0)<0 else a

@lru_cache(maxsize=4096)
def side(t,ops):
 D=Base[t];N=16
 V=[tuple(2*int(i==j) for j in range(N)) for i in range(N)];Q=list(D['nodes'][:N]);ids={v:(i,1) for i,v in enumerate(V)};idx=[(i,1) for i in range(N)]
 def emit(R,S=None,c=1):
    i,sign=R;a=V[i];x=tuple(v*sign for v in a)
    if S is None:
        out=mul(x,c);assert all(F(f)*c==d for f,d in zip(x,out));new=('sca',i,c)
        zsign=sign
    else:
        j,r=S;out=add(x,V[j],r*c);new=('add',(i,F(sign)),(j,F(r*c)));zsign=1
    if not any(out):raise ValueError('zero after composition: invariant of invertible coordinate substitution')
    u=canon(out);ss=1 if u==out else -1
    if u in ids:
        j,s=ids[u];return j,s*ss
    j=len(V);V.append(out if zsign==1 else neg(out));Q.append(new);ids[u]=j,ss*zsign
    return j,zsign
 for i,j,c in ops:idx[i]=emit(idx[i],idx[j],c)
 for op,a,b in D['nodes'][N:]:
    if op=='sca':idx.append(emit(idx[a],c=b))
    else:
        i,s=idx[a[0]];j,r=idx[b[0]];idx.append(emit((i,s*a[1]),(j,r*b[1])))
 outputs=[(idx[i][0],F(idx[i][1])*s) for i,s in D['outputs']]
 R=prune(dict(nin=N,nodes=Q,outputs=outputs))
 return sum(info(R).values()),R

def evaluate(seq):
 allops=[shifts(*cmd) for cmd in seq];S=[];C=[]
 for t in range(3):
    ops=tuple(x for y in allops for x in y[t]);f,R=side(t,ops);C.append(f+(32 if t==2 else 0));S.append(R)
 return sum(C),C,S

def save(seq,tag):
 score,split,S=evaluate(seq);R=transpose(S[2]);assert tensor_ok(calc(S[0])[1],calc(S[1])[1],calc(R)[1])==[0,0,0]
 for t,k in enumerate(('L','R','Pt')):Path(f'{tag}-{k}.slp').write_text(fmt(S[t]))
 Path(f'{tag}-P.slp').write_text(fmt(R));return dict(score=score,slot_costs=split,transforms=seq,stem=tag)

def run(depth):
 A=[(q,i,j,s) for q,i,j,s in product(range(3),range(4),range(4),(-1,1)) if i!=j];best=[]
 for t in A:
    x=(t,);score,split,_=evaluate(x);best.append((score,tuple(split),x))
 first=sorted(best)[:18]
 print('best elementary',first[:5],flush=True)
 if depth>=2:
    for t,u in combinations(A,2):
        if t[0]==u[0]:continue # distinct axes commute; retain all elementary pairs on different axes
        x=(t,u);score,split,_=evaluate(x);best.append((score,tuple(split),x))
 if depth>=3:
    seq=[x[-1] for x in sorted(best) if len(x[-1])==2][:75]
    for t in seq:
      q={a[0] for a in t}
      for u in A:
        if u[0] in q:continue
        x=tuple(sorted(t+(u,)));score,split,_=evaluate(x);best.append((score,tuple(split),x))
 z=[];seen=set()
 for n,(s,c,t) in enumerate(sorted(set(best))[:25]):z.append(save(t,f'AXIS-{depth}-{n}'))
 Path(f'AXIS-SHEAR-DEPTH{depth}.json').write_text(json.dumps(z,indent=2)+'\n');print('overall',z[:8],flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 2)
