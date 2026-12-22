"""Hybrid Koszul row/column compression designed for pinned factor pairs."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as mp
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables

def wedges(h,b,c,p,T,d):
    L=list(it.combinations(range(d[h]),p));R=list(it.combinations(range(d[h]),p+1));Q0={w:i for i,w in enumerate(R)}
    E=co.defaultdict(list)
    for t,z in T.items():E[t[b]].append((t[h],t[c],z))
    K=[]
    def wedge(w,i):return Q0[tuple(sorted((*w,i)))],(-1)**sum(j<i for j in w)
    for w,j in it.product(L,range(d[b])):
        Z={}
        for i,k,z in E[j]:
            if i not in w:
                q,e=wedge(w,i);row=q*d[c]+k
                Z[row]=Z.get(row,Q(0))+z*e
                if not Z[row]:Z.pop(row)
        K.append(Z)
    return L,R,wedge,K

def compress(h,b,c,p,T,d,edges,modes,base):
    L,R,wedge,K=base
    D=[];Y=[]
    for (a0,u,a1,v),z in zip(edges,modes):
        F={a0:u,a1:v}
        if h in F:
            u=F[h]
            if b in F:
                E=co.defaultdict(dict);v=F[b]
                for i,w in enumerate(L):
                    for j,e in enumerate(u):
                        if e and j not in w:
                            k,s=wedge(w,j)
                            for l,f in enumerate(v):
                                if f:E[k][i*d[b]+l]=e*f*s
                D.extend(E.values())
            else:
                assert c in F
                v=F[c]
                for w in L:
                    Z={}
                    for j,e in enumerate(u):
                        if e and j not in w:
                            k,s=wedge(w,j)
                            for l,f in enumerate(v):
                                if f:Z[k*d[c]+l]=e*f*s
                    if Z:Y.append(Z)
        elif z==0:
            v=F[b]
            for i in range(len(L)):D.append({i*d[b]+j:e for j,e in enumerate(v)if e})
        else:
            v=F[c]
            for i in range(len(R)):Y.append({i*d[c]+j:e for j,e in enumerate(v)if e})
    D=list(pivots(D).values());Y=list(pivots(Y).values())
    n=len(R)*d[c];Z=[w.copy()for w in K]
    for i,W in enumerate(D):
        for j,z in W.items():Z[j][n+i]=z
    z=len(dependencies([*Y,*Z],mp.P)[0])-len(Y)-len(D)
    return z,len(D),len(Y)
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];d=H['shape']
 T={tuple(t):Q(z)for t,z in H['residual']};R=tables()
 I=[];E=[]
 for h in range(3):
    for i,(u,g,v)in enumerate(R[h]):
        j=[k for k,t in enumerate(R[g])if t[0]==v]
        if h<g:
            I.append(((h,i),(g,j[0])));E.append((h,tuple(map(Q,u)),g,tuple(map(Q,v))))
 assert len(I)==6
 Qs=co.defaultdict(list)
 for J in it.product(range(4),repeat=3):
    P=tuple(i for i,((a,j),(b,k))in enumerate(I)if J[a]!=j or J[b]!=k)
    Qs[P].append(J)
 print('edge-set types',len(Qs),flush=True)
 V=[];live=set(Qs);H=co.Counter();clock=time.monotonic()
 for p in (1,2,3):
    if time.monotonic()-clock>110 or not live:break
    for h in range(3):
        if time.monotonic()-clock>110 or not live:break
        b,c=(h+1)%3,(h+2)%3;B=wedges(h,b,c,p,T,d)
        per=math.comb(d[h]-1,p)
        for A in sorted(live,key=lambda z:(-len(z),z)):
            if time.monotonic()-clock>110:break
            K=[E[i]for i in A]
            opts=[(0,)if h in (a,b0)else (0,1)for a,u,b0,v in K]
            for z in it.product(*opts):
                n,r,q=compress(h,b,c,p,T,d,K,z,B)
                H[p,len(A)]+=1
                V.append(dict(edges=A,axis=h,degree=p,split=z,rank=n,source=r,target=q,threshold=(13-len(A))*per))
                if n>(13-len(A))*per:
                    live.remove(A)
                    print('excluded',A,'profiles',len(Qs[A]),'rank',n,'target', (13-len(A))*per,'p',p,'h',h,'live',len(live),flush=True)
                    break
 print('remaining',len(live),sum(len(Qs[k])for k in live),'effort',dict(H),flush=True)
 with Path('FMM-A1382-pair-pin-annihilator-koszul-result.json').open('x')as file:
    json.dump(dict(edges=I,remaining=[(A,Qs[A])for A in sorted(live)],tests=V),file)
if __name__=='__main__':main()
