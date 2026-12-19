"""Parametric E51 doubled cohort prices in a matched uneven Strassen/Winograd box."""
from pathlib import Path
from itertools import product,permutations
from math import comb
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from scout_E35_one_defect_outer_frontier import local,RULES,winograd_certificate,support,check

def r51(d,k):
    n=2*d+1;r=(2*n**3+21*n*n+28*n-33)//6
    return r-2*d*d-6*d-k*(8*d+k)-2*comb(k,3)-d-2*k

def cost(L,outer,U):
    prev,next,rep=local(L,outer,U)
    K=tuple(min(max(U[i][a]for a,b in outer[i]),max(U[i][b]for a,b in outer[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    if X[2]==X[1] and X[2]%2 and X[0]<=X[1]-2:
        n=X[2];d=n//2;k=2*d-X[0]
        if 1<=k<=d-4:
            base=r51(d,k)
            prev=min(prev,next,base);next=min(next,prev);rep=None
            s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3
            def band(k,j):
                if j==(k+1)%3:h=max(U[j][b]for a,b in outer[k]if U[k][a]>=K[k])
                else:h=max(U[j][a]for a,b in outer[j]if U[k][b]>=K[k])
                return max(0,K[j]-h)
            for a,b in ((i,j),(j,i)):
                v,w=band(a,b),band(b,s)
                r=base-(d-k)*v-d*w-min(k-1,w)-(d-1)*int(w==X[0])
                if r<next:next=r;rep=dict(leaf=K,axis_to_native=(s,a,b),widths=(v,w),d=d,k=k,prior=prev,rank=r)
            return prev,next,rep
    return next,next,None

def run():
    t0=time.monotonic();L=leaves();base=dict(L)
    for W in json.loads((HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json').read_text())['results']:
        for k,r in [(tuple(W['sorted_shape']),W['new'])]:base[k]=min(base[k],r)
    for W in json.loads((E/'F44-UNIFORM-CROSS-GROUP-PORTFOLIO-cap96.json').read_text())['results']:
        q=tuple(W['shape']);base[q]=min(base[q],W['rank'])
    for W in json.loads((HERE/'B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json').read_text())['results']:
        q=tuple(sorted(W['shape']));base[q]=min(base[q],W['strong_incidence'])
    R=[('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]
    T=[]
    for f,X in R:
        Q=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in X);check(Q,(2,2,2));T.append((f,support(Q,(2,2,2))))
    cases=set()
    for d in range(7,24):
        n=2*d+1
        for k in range(1,d-3):
            a=2*d-k
            for s,t,b in product(range(1,5),range(1,4),range(1,4)):
               if a-s<1:continue
               W=((a,a-s),(n,n-b),(n-t,n))
               for p in (W,(W[0],W[2],W[1]),(W[1],W[0],W[2])):
                 for q in product(*[(X,tuple(reversed(X)))for X in p]):cases.add(q)
    P={};count=0
    for U in sorted(cases):
        s=tuple(map(sum,U));x=tuple(sorted(s))
        if max(x)>96:continue
        row=P.setdefault(x,[base[x],base[x],None,None])
        for f,G in T:
            R=[cost(L,X,U)for X in G];o=sum(a for a,b,c in R);b=sum(b for a,b,c in R);count+=1
            if o<row[0]:row[0]=o;row[2]=dict(stencil=f,shape=s,widths=U)
            if b<row[1]:row[1]=b;row[3]=dict(stencil=f,shape=s,widths=U,repairs=[dict(j=i,**q)for i,(a,b,q)in enumerate(R)if q])
    W=[]
    for x,(a,b,O,N)in P.items():
        if b<a:W.append(dict(sorted_shape=x,old=a,new=b,gain=a-b,**N))
    W.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
    Q=dict(scanned_cases=count,targets=len(P),wins=len(W),results=W,seconds=time.monotonic()-t0,scope='same uneven partitions/two outer stencils and prior one/two-defect bands, F44 and known recent grouped and one-defect direct improvements; excludes novel C-bond+B stacking')
    (HERE/'B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json').write_text(json.dumps(Q,indent=2)+'\n')
    print({k:v if k!='results'else v[:8]for k,v in Q.items()},flush=True)
if __name__=='__main__':run()
