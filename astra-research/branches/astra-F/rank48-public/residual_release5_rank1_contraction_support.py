#!/usr/bin/env python3
"""Try conditional matroid union certificates for each possible light rank-one outer slice."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,time,sys
from residual_release4_outer_matroid_deficiency import spaces,T2
from residual_structure import rank
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
def makepal(U):
    P={0:0};L=[]
    for a in list(U)+[1,2,4]:
        if a not in P:
            j=len(L);L.append(a);P.update({x^a:v^(1<<j) for x,v in P.items()})
    return P
def outer_word(E):
    return sum(T2((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in E)<<(9*i+3*j+k) for i,j,k in product(range(3),repeat=3))
def rank_cut(S,E,m):
    r=[]
    for q in range(8):
        a,b=(m+1)%3,(m+2)%3
        r.append(rank([T2(t[b] for t in E if t[a]>>i&1 and (t[m]&q).bit_count()%2) for i in range(3)]))
    R={A:(sum(r[q] for q in A)+len(A)//2-1)//(len(A)//2) for A in S if len(A)>1}
    return {U:max([0]+[v for A,v in R.items() if not any((q&r).bit_count()%2 for q,r in product(A,U))]) for U in S}
def main():
    H=json.loads((D/(N+'_release5_hard_embedding.json')).read_text());A=[tuple(v>>8 for v in x) for x in H['outer_factors']];assert A[2][2]==4 and not any(q[2]&4 for j,q in enumerate(A) if j!=2)
    S=spaces(3);B={u:makepal(u) for u in S};cache={};out=[]
    for f in (0,1):
        a=A[2][f];b=A[2][1-f]
        pool1=[[(A[2][0],A[2][1],q)] for q in range(4,8)]
        pool2=[]
        for z,c,d in product(range(8),range(4,8),range(4,8)):
            if f==0:pool2.append([(a,z,c),(a,z^b,d)])
            else:pool2.append([(z,a,c),(z^b,a,d)])
        D0=[];tic=time.monotonic()
        for typ,pool in [(1,pool1),(2,pool2)]:
            old=[x for j,x in enumerate(A) if typ!=1 or j!=2]
            assert any(all(rank(([a] if m==f else [])+[x[m] for j,x in zip(P,old) if j==m])-(m==f)==P.count(m) for m in range(3)) for P in product(range(3),repeat=len(old)))
            allowed=[list(S) for i in range(3)];allowed[f]=[u for u in S if a in u]
            for T in pool:
                newE=A+T;k=(typ,f,outer_word(newE))
                if k not in cache:
                    C=[rank_cut(S,newE,m) for m in range(3)];crit=[];counts=Counter()
                    for U in product(*allowed):
                        ds=[len(u).bit_length()-1 for u in U];e=sum(any(v[i] not in U[i] for i in range(3)) for v in old);lim=8-sum(ds)-e
                        if lim<0:continue
                        if max(C[i][U[i]] for i in range(3))>lim:continue
                        X=[(i,j,k) for i,j,k in product(range(3),repeat=3) if i>=ds[0] or j>=ds[1] or k>=ds[2]]
                        def flat(v):
                            a,b,c=[B[U[i]][v[i]] for i in range(3)]
                            return sum(((a>>i)&(b>>j)&(c>>k)&1)<<z for z,(i,j,k) in enumerate(X))
                        Q=T2(flat(t) for t in newE)
                        if not Q:crit.append((U,lim,0));continue
                        if lim==0:continue
                        D1={flat(t) for t in product(range(1,8),repeat=3)};D1.add(0)
                        if Q in D1:crit.append((U,lim,1));continue
                        if lim==1:continue
                        if any(Q^x in D1 for x in D1):crit.append((U,lim,2));continue
                        if lim==2:continue
                        D2={x^y for x in D1 for y in D1}
                        if any(Q^x in D2 for x in D1):crit.append((U,lim,3));continue
                        if lim==3:continue
                        if any(Q^x in D2 for x in D2):crit.append((U,lim,4));continue
                        if lim==4:continue
                        if any(Q^x^y in D2 for x in D1 for y in D2):crit.append((U,lim,5));continue
                        assert lim<=5
                    cache[k]=crit
                D0.append({'forced_mode':f,'terms':T,'type':typ,'failures':cache[k]})
        print('forced mode',f,'profiles',len(D0),'closed',sum(not p['failures'] for p in D0),'seconds',round(time.monotonic()-tic,1),flush=True)
        out+=D0
    (D/(N+'_hard5_rank1_contraction_conditional_matroid.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
