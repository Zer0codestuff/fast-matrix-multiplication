from itertools import product
from collections import defaultdict,deque
from pathlib import Path
import numpy as np
import json

M=(11,11,13)
pairs=lambda i,k,j:(2*i+k,2*k+j,2*j+i)
triples=list(map(lambda t:pairs(*t),product(range(2),repeat=3)))
def good(P,t):
    return all(a>>b&1 for a,b in zip(P,t))
physical=tuple(t for t in triples if good(M,t))
root=M
nums=list(map(int,Path('F592_TEMPLATE_INPUT.txt').read_text().split()))
nt,off=nums[:2];ind=2+off
full=[]
for i in range(nt):
    n=nums[ind];ind+=1
    full.append([tuple(nums[ind+3*j:ind+3*j+3]) for j in range(n)])
    ind+=3*n
assert ind==len(nums)
controls=triples
# per-leg affine suffix permutations
ls=np.zeros((3,4,16,16),dtype=np.int16)
for k,c,P,A in product(range(3),range(4),range(16),range(16)):
    ls[k,c,P,A]=sum(1<<s for s in range(4) if (M[k]>>s&1) and any(P>>(a^(c&s))&1 for a in range(4) if A>>a&1))
mk=lambda p:(int(p[0])<<8)|(int(p[1])<<4)|int(p[2])
un=lambda s:(s>>8,s>>4&15,s&15)
F=np.zeros((len(full),8,3),dtype=np.int16)
for i,L in enumerate(full):F[i,:len(L),:]=L
alive=np.zeros(4096,dtype=bool)
for s in range(4096):alive[s]=any(good(un(s),t) for t in physical)
def children(P,C,A):
    N=np.zeros(A.shape[:-1],dtype=np.int16)
    for k in range(3):N|=ls[k,C[k],P[k],A[...,k]]<<(8-4*k)
    return np.where(alive[N],N,0)
def ghosts(P,C):
    anygood=lambda A:any(all((P[k]>>(A[k]^(C[k]&t[k]))&1) for k in range(3)) for t in physical)
    vs=[a for a in product(range(4),repeat=3) if anygood(a)]
    true=sorted(set(vs)&set(triples))
    if not true:return [()]
    mask=(1<<len(true))-1
    unit={t:1<<i for i,t in enumerate(true)}
    verts=[[(a,[(a>>j)&1 for j in range(4)]) for a in range(1,16)]]*3
    cand=defaultdict(set)
    for u,v,w in product(*verts):
        cov=0
        for a,b,c in vs:
            if u[1][a] and v[1][b] and w[1][c]:
                key=unit.get((a,b,c),0)
                if not key:
                    cov=0;break
                cov|=key
        if cov:
            N=mk(tuple(ls[k,C[k],P[k],A[0]] for k,A in enumerate((u,v,w))))
            assert alive[N]
            cand[cov].add(N)
    todos=[set() for _ in range(mask+1)];todos[0]={()}
    for S in range(1,mask+1):
        bit=S&-S
        for T,L in cand.items():
            if T&bit and T&S==T:
                for n in L:
                    for R in todos[S^T]:todos[S].add(tuple(sorted((*R,n))))
    return todos[-1]
def main():
    init=mk(root);q=deque([init]);seen={init};rows={};ng=0
    while q:
        s=q.popleft();P=un(s);out={}
        for i,C in enumerate(controls):
            K=children(P,C,F)
            for ti,R in enumerate(K):
                r=tuple(sorted(int(x) for x in R if x))
                out.setdefault(r,('base',i,ti))
            for r in ghosts(P,C):
                if r not in out:
                    ng+=1
                    out[r]=('ghost',i,0)
        rows[s]=out
        for R in out:
            for n in R:
                if n not in seen:seen.add(n);q.append(n)
    ss=sorted(rows);A={s:np.array([list(r)+(8-len(r))*[0] for r in O],dtype=np.int16) for s,O in rows.items()}
    w=alive.astype(np.float64);last=0
    for z in range(150):
        W=np.zeros(4096); out={};gap=[]
        for s in ss:
            V=w[A[s]].sum(axis=1)
            i=int(V.argmin())
            W[s]=V[i];out[s]=i
        base=W[init]
        w=W/base
        if z%10==0 or z==149:gap.append(float(max(abs(w-W/base))))
        last=base
    Mx={s:tuple(x for x in A[s][i].tolist() if x) for s,i in out.items()}
    active=set();todo=[init]
    while todo:
        s=todo.pop()
        if s in active:continue
        active.add(s);todo.extend(Mx[s])
    d={s:k for k,s in enumerate(sorted(active))}
    L=np.zeros((len(active),len(active)),dtype=np.int64)
    for s in active:
        for n in Mx[s]:L[d[s],d[n]]+=1
    rho=float(max(abs(x) for x in np.linalg.eigvals(L)))
    print(json.dumps(dict(states=len(ss),actions=sum(map(len,rows.values())),new_rect_actions=ng,
      root=init,root_rho=rho,last_ratio=last,root_exp=float(np.log2(rho)),matrix=L.tolist(),
      actions_used={s:{'choice':list(rows[s].values())[out[s]],'children':Mx[s]} for s in sorted(active)},
      exact_catalogue_floor_at_root=2.0,bclr2_expected=float(np.sqrt(14))),indent=2))
if __name__=='__main__':main()
