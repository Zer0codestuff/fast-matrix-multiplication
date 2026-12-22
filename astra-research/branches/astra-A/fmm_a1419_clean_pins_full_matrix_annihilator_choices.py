"""Exhaust all compact flattening-side choices for pair-mask free vectors."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as mp
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue

def ray(W):
    a=next(x for x in W if x);return tuple(z/a for z in W)

def main():
 H=json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text());R=[]
 for idx in (3,2,1,4):
    Z=next(u for u in H if u['idx']==idx);d=Z['shape'];T={tuple(t):Q(z)for t,z in Z['tensor']};r=Z['allowance']
    E=[{int(h):tuple(map(Q,u))for h,u in P.items()}for P in Z['pin_vectors']];F=[];closed=False
    for h in range(3):
        b,c=(h+1)%3,(h+2)%3;n=d[h]
        S=list(dict.fromkeys(ray(P[h])for P in E if h in P))
        if len(S)>14:continue
        L=[];C={}
        for P in E:
            W=[]
            if h not in P:
                L.append({i*d[c]+j:u*v for i,u in enumerate(P[b]) for j,v in enumerate(P[c])if u and v})
            else:
                q=S.index(ray(P[h]))
                if b in P:
                    W=[{i*d[c]+k:u for i,u in enumerate(P[b])if u}for k in range(d[c])]
                else:
                    W=[{k*d[c]+j:v for j,v in enumerate(P[c])if v}for k in range(d[b])]
                C.setdefault(q,[]).extend(W)
        M=[{}for _ in range(n)]
        for t,z in T.items():M[t[h]][t[b]*d[c]+t[c]]=z
        count=co.Counter();best={}
        for I in it.product(range(2),repeat=len(S)):
            J=[S[i]for i,u in enumerate(I)if u]
            W=sp.Matrix(J)if J else sp.zeros(0,n)
            K=W.nullspace()
            if len(K)<=r:continue
            if len(I)!=len(S):raise Exception()
            B=pivots([*L,*(v for i,u in enumerate(I)if not u for v in C[i])])
            Y=[]
            for x in K:
                V={}
                for j,u in enumerate(x):
                    if u:mp.add(V,M[j],Q(u))
                Y.append(residue(V,B))
            q=len(dependencies(Y,mp.P)[0]);count[q]+=1
            if q>best.get('rank',-1):best=dict(rank=q,selected=[i for i,u in enumerate(I)if u])
            if q>r:
                F.append(dict(mode=h,counts=count,best=best));closed=True
                print('CLOSED',idx,h,q,'threshold',r,'basis rays',len(S),flush=True);break
        else:F.append(dict(mode=h,counts=count,best=best))
        if closed:break
    print(idx,'closed',closed,'best',[(k['mode'],k['best'])for k in F],flush=True)
    R.append(dict(idx=idx,closed=closed,tests=F))
 with Path('FMM-A1419-clean-pins-full-matrix-annihilator-choices-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
