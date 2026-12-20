"""Preserve/replace old raw zeros while clearing both missing gamma pair directions."""
from pathlib import Path
from itertools import product,permutations
from collections import Counter,defaultdict
from random import Random
from fractions import Fraction as F
import sys,json,time
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from E35_logical_potential_exact import directions
from complete_fmm_crop import rows
from apply_E35_logical_potential_cover import Eq,add
from install_E51_column_aggregate import normalize
from E35_masked_pair_gram_probe import apply
from E35_masked_pair_dense_lift import verify_pair
from E35_odd_triangle_star_potential_materialize import verify

def prep(d):
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1));tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A)
    def maps(k,**opt):
        U,V=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,**opt);R=rows(U);r=S[k]*S[(k+1)%3]
        L=[R(x)for x in V];base=[{i:c for i,c in W.items()if i<r}for W in L]
        return base,[{i-r:c for i,c in W.items()if i>=r}for W in L]
    data={}
    for k in (0,2):
        A,C=maps(k,synthetic_column_ghost=True)
        B,D=maps(k,ghost=(2*d,directions(d),'coherent'),free_gamma=True)
        assert A==B
        E=[dict(F0,**{})|{j+S[k]:c for j,c in F1.items()}for F0,F1 in zip(C,D,strict=True)]
        data[k]=(A,E,S[k]+2*d+1)
    return tuple(S),tags,data,maps

def options(data,work,pin,tries,seed):
    A,B,m=data;R=Eq()
    for i in pin:
        if R.add(B[i],{j:-c for j,c in A[i].items()})<0:return []
    D=defaultdict(list)
    for i in work:
        if not B[i] or i in pin:continue
        X,Y=R.reduce(B[i],{j:-c for j,c in A[i].items()})
        if not X:continue
        p=X[min(X)];key=tuple((j,c/p)for j,c in sorted(X.items())),tuple((j,c/p)for j,c in sorted(Y.items()))
        D[key].append(i)
    rng=Random(seed);res=[];groups=[(x,y,L,sum(not A[i]for i in L))for (x,y),L in D.items()]
    for z in range(tries):
        v=R.copy();scale=[16,8,2,1.3,1,.8][z%6]
        for x,y,L,h in sorted(groups,key=lambda row:(-(len(row[2])+(scale-1)*row[3])*(.8+.4*rng.random()if z>=6 else 1),len(row[0])+len(row[1]))):
            v.add(x,y)
            if len(v.R)==m:break
        S=v.solution(m);P=[]
        for a,b in zip(A,B,strict=True):
            X=a.copy()
            for j,c in b.items():add(X,S[j],c)
            P.append(X)
        assert all(not P[i] for i in pin)
        idx={i for i in work if not P[i]}
        dupe=any(z==idx for _,_,z in res)
        if not dupe:res.append((S,P,idx))
    return sorted(res,key=lambda X:(-len(X[2]),sum(map(len,X[0]))))[:4]

def run(d,T=10):
    t0=time.monotonic();S,tags,D,maps=prep(d);N=len(tags);I={g:j for j,g in enumerate(tags)}
    A,C=(D[k][0]for k in (0,2))
    ans=None;checks=0;good=0;stat=[]
    for h,L in dict.fromkeys([(2,3),(0,1),(1,0),(0,d-1),(d-1,0),(1,2),(2,1),(d-1,1),(1,d-1),(2,d-1),(d-1,2)]):
        B,G=maps(1,gamma_anchor=(h,L),free_gamma=True)
        V=[W.get(0,F(0))for W in G]
        null=[i for i,w in enumerate(V)if w and not B[i]and A[i]and C[i]]
        frozen={i for i in range(N)if B[i]or V[i]};initial={i for i in frozen if B[i]and A[i]and C[i]}
        r0=len(initial)
        print('anchor',h,L,'initial',r0,'target',[tags[i]for i in null],flush=True)
        for mask in product((0,2),repeat=len(null)):
            pin=[tuple(i for i,k in zip(null,mask)if k==s)for s in (0,2)]
            for j in (0,1):
                k,l=((0,2)if j==0 else (2,0));V0=C if j==0 else A;P=pin[j];Q=pin[1-j]
                U=options(D[k],frozen&{i for i,W in enumerate(V0)if W},P,T,int(20000*d+1000*h+100*L+10*j+sum(mask)))
                for X0,F0,_ in U:
                    R=options(D[l],frozen&{i for i,W in enumerate(F0)if W},Q,T,int(20000*d+1000*h+100*L+10*j+sum(mask)+1))
                    for X1,F1,_ in R:
                        W0,W1=(F0,F1)if j==0 else (F1,F0);P0={i for i in frozen if W0[i]and W1[i]};P1={i for i in P0 if not B[i] and V[i]}
                        r=len(P0-P1);checks+=1
                        if P1:continue
                        good+=1
                        if ans is None or r<ans[0]:
                            ans=(r,(h,L),(X0,X1)if j==0 else (X1,X0),W0,B,W1,V,r0)
                            print('record','rank before gamma',r,'basis stock at anchor',r0,'trials',checks,flush=True)
    if ans:
        r,anchor,X,A,B,C,V,old=ans
        J=dict(shape=S,d=d,best_raw_rank=r,stock_same_anchor=old,B_anchor=anchor,coefficients={k:[[(j,str(c))for j,c in sorted(F0.items())]for F0 in F1]for k,F1 in zip((0,2),X)},tests=checks,feasible=good,seconds=time.monotonic()-t0,scope='greedy exact affine row-zero cover, not optimum; dense Gamma pivot only if all inactive nonzero pair rows clear')
        Path(f'B-E35-UNMASKED-GAMMA-GHOST-SCOUT-d{d}.json').write_text(json.dumps(J,indent=2)+'\n')
        if r>len(tags)-len(__import__('compile_E35_odd_steiner').drops(d,(0,1),True)):print('dominated',r,flush=True);return
        U=[];H={}
        for i,W in enumerate(zip(A,B,C,strict=True)):
            if not all(W):continue
            X=[normalize(K)for K in W];v=X[0][0]*X[2][0]
            if V[i]:H[len(U)]=V[i]*v
            U.append((v*X[1][0],tuple(tuple(X0)for _,X0 in X)))
        assert len(U)==r
        yes,c,q=verify_pair(U,1,H);assert yes
        i=min(H);U=apply(U,1,[(i,[(j,-v/H[i])for j,v in H.items()if j!=i])]);rank=len(U);name='x'.join(map(str,S))+f'_m{rank}_Q_B-E35-UNMASKED-GAMMA-GHOST';J.update(rank=rank,physical=verify(S,U,name,[[],[],[]]),A_holes=[],B_holes=[],C_holes=[],pair_coefficients=c,pair_summands=q)
        Path(name+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='coefficients'},flush=True)
    else:print('no feasible',checks,int(time.monotonic()-t0),flush=True)

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 10)
