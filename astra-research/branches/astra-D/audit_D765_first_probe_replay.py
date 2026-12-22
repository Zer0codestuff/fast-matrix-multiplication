#!/usr/bin/env python3
"""Exact one-extra D765 trigger fixture; literal elementary shears, no reserve."""
from collections import defaultdict
from fractions import Fraction as Q
import hashlib, json
from itertools import product
from pathlib import Path

J,JP,K1,K2,H1,H2=range(6)
P,M1,M2,TJP,TK1,TK2=range(6,12)
B,L1,L2=range(6,9)
H=7
FIX_X={P:{J:1,JP:-1},TJP:{J:-1,JP:1},TK1:{J:-1,K1:1},TK2:{J:-1,K2:1}}
FIX_Y={L1:{K1:1,H1:-1},L2:{K2:1,H2:-1}}
STARS=[(M1,K1),(M1,H1),(M2,K2),(M2,H2),(J,B),(JP,B),(K1,B),(K2,B)]
EXTRA=len(STARS)+1
TAIL={(M1,L1):-H,(M2,L2):-H,(TK1,L1):1,(TK2,L2):1}
PSTAR={site:i for i,site in enumerate(STARS,1)}
R=6+len(STARS)
def plus(u,v,lam=1):
    a=defaultdict(Q,u)
    for i,x in v.items():a[i]+=lam*x
    return {i:x for i,x in a.items() if x}
def vec(i):return {i:Q(1)}
def sums(ts):
    t=defaultdict(Q)
    for a,b,c in ts:
        for i,j,k in product(a,b,c):t[i,j,k]+=a[i]*b[j]*c[k]
    return {k:x for k,x in t.items() if x}
def canon_one(ts):
    sig=[]
    for a in ts:
        if not a:return None
        a=sorted(a.items())
        sig.append((a[0][1],tuple((i,x/a[0][1]) for i,x in a)))
    return (sig[0][0]*sig[1][0]*sig[2][0],*(p for _,p in sig))
def same_ray(a,b):
    if set(a)!=set(b): return False
    k=min(a)
    return all(a[i]*b[k]==b[i]*a[k] for i in a)
def matrix_rank(columns):
    piv={}
    for col in columns:
        q=dict(col)
        while q:
            j=min(q)
            if j not in piv:
                piv[j]={i:x/q[j] for i,x in q.items()};break
            q=plus(q,piv[j],-q[j])
    return len(piv)
def reductions(ts):
    out=[]
    for a in range(3):
        groups=defaultdict(list)
        for t in ts:
            ray=tuple((j,v/t[a][min(t[a])]) for j,v in sorted(t[a].items()))
            groups[ray].append(t)
        for ray,ps in groups.items():
            for b in range(3):
                if a!=b and matrix_rank([t[b] for t in ps])<len(ps):
                    out.append((a,b,ray,len(ps)))
    return out

def chart(labels,y,require=True):
    X={i:{j:Q(k) for j,k in FIX_X.get(i,{}).items()} for i in range(6,12)}
    Y={i:{j:Q(k) for j,k in FIX_Y.get(i,{}).items()} for i in range(6,9)}
    X[M1]={K1:Q(labels[0]-H),H1:Q(labels[0])};X[M2]={K2:Q(labels[1]-H),H2:Q(labels[1])}
    Y[B]={i:Q(y) for i in (J,JP,K1,K2)}
    residual={ (i,j):xx for i in X for j in Y if (xx:=sum(a*Y[j].get(k,0) for k,a in X[i].items())-TAIL.get((i,j),0))}
    if require:assert not residual
    return X,Y,residual
def canonical(labels,y):
    X,Y,_=chart(labels,y)
    ts=[]
    for z in range(6):
        a=plus(vec(z),{i:X[i][z] for i in X if X[i].get(z,0)})
        b=plus(vec(z),{i:Y[i][z] for i in Y if Y[i].get(z,0)})
        ts.append((a,b,vec(0)))
    for i,j in STARS:
        k=PSTAR[i,j];v=X[i].get(j,0) if i>=6 else Y[j].get(i,0)
        ts.append((vec(i),vec(j),plus(vec(k),vec(0),-v)))
    return ts
S={(i,i,0):Q(1) for i in range(6)}
for i,row in FIX_X.items():
    for k,v in row.items():S[i,k,0]=Q(v)
for j,col in FIX_Y.items():
    for k,v in col.items():S[k,j,0]=Q(v)
for (i,j),v in TAIL.items():S[i,j,0]=Q(v)
for (i,j),k in PSTAR.items():S[i,j,k]=Q(1)
A=plus(vec(J),{P:Q(1),TJP:Q(-1),TK1:Q(-1),TK2:Q(-1)})
E=(A,plus(vec(J),vec(B)),vec(EXTRA))
T=dict(S);T.update(sums([E]))
for labels in [(H,H),(H-2,H),(H,H+1),(-7,13),(Q(100,3),Q(1,4))]:
    t=canonical(labels,0)
    assert sums(t+[E])==T and not reductions(t+[E])
for labels in [(H-2,H),(H,H+1),(-7,13)]:
    for y in (Q(-13,19),Q(1),Q(100,7)):
        X,Y,res=chart(labels,y,False)
        assert set(res)=={(r,B) for r,l in zip((M1,M2),labels) if l!=H}
        assert matrix_rank([{i:res.get((i,B),0) for i,_ in res if res[i,B]}])==1

t=canonical((H,H),0)+[E]
count=0
def check(t):
    assert sums(t)==T
    sig=[canon_one(m) for m in t]; assert None not in sig and len(set(sig))==len(t)
def shear(i,j,s,u,v,w):
    # Fixed axis w; move opposite B-columns and C-decoders of a matrix dyad pair.
    global count
    f=list(t[i]);g=list(t[j]);assert same_ray(f[w],g[w]) and f[w]==g[w]
    f[u]=plus(f[u],g[u],s)
    g[v]=plus(g[v],f[v],-s)
    t[i],t[j]=tuple(f),tuple(g)
    count+=1;check(t)

base=6+STARS.index((J,B))
for k in (JP,K1,K2):
    shear(J,k,1,0,1,2)
    shear(base,6+STARS.index((k,B)),1,0,2,1)
assert t[J][0]==t[base][0]
shear(J,base,1,1,2,0)
for k in (K2,K1,JP):
    shear(J,k,-1,0,1,2)
    shear(base,6+STARS.index((k,B)),-1,0,2,1)
assert t==canonical((H,H),1)+[E]
assert t[J][:2]==t[-1][:2] and reductions(t)
t[J]=(t[J][0],t[J][1],plus(t[J][2],t[-1][2]))
t.pop()
check(t)
assert len(t)==R and not reductions(t)

result={'S_rank':R,'S_augmented_rank':R,'start_terms':R+1,'literal_count_preserving_flips':count,
        'final_binary_reductions':1,'fixed_augmented_tensor_nonzeros':len(T),
        'negative_base_reducibility_tests':4,'wrong_label_nonzero_y_rejected':9,
        'tail_E_pb':T[P,B,EXTRA],
        'scope':'Exact small direct D765 probe and literal release sequence, not a proof of source/compiler or arbitrary-state negative soundness.'}
result['tail_E_pb']=int(result['tail_E_pb'])
Path('audit-D765-first-probe.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
