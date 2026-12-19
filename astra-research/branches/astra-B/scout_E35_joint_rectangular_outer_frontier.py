"""Matched two-by-two exact outer palette, new simultaneous E35 A and B suffix rectangles."""
from itertools import product
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from scout_E35_one_defect_outer_frontier import local,r1,weak,RULES,winograd_certificate,support,check
from compare_B_mask_projection_fixedpoint import close

def rank_table():
    n=96;K=((a,b,c)for a in range(1,n+1)for b in range(a,n+1)for c in range(b,n+1))
    R=dict(zip(K,map(int,(HERE/'B-MASK-PROJECTION-MATCHED-PRIOR-cap96.txt').read_text().split()),strict=True))
    for f in ('B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','B-E35-NESTED-BAND-OUTER-FRONTIER-cap96.json','B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json'):
        for J in json.loads((HERE/f).read_text())['results']:
            K=tuple(J['sorted_shape']);R[K]=min(R[K],J['new'])
    for J in json.loads((HERE/'B-E35-THREE-BAND-OUTER-PATTERNS-cap96.json').read_text())['winners']:
        K=tuple(J['sorted']);R[K]=min(R[K],J['rank'])
    return close(R)

def term(L,F,U):
    hi=[max(v)for v in U]
    K=tuple(min(max(U[i][a]for a,b in F[i]),max(U[i][b]for a,b in F[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    m=L[X];d=X[-1]//2
    if X[0]<10 or X[-1]%2==0 or X[0]!=X[1]-1 or X[1]!=X[2]:
        if X[0]==X[1] and X[0]==X[2]-1 and X[0]>=8 and X[2]%2:m=local(L,F,U)[0]
        return m,m,None
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][b]for a,b in F[k]if U[k][a]>=t)
        else:h=max(U[j][a]for a,b in F[j]if U[k][b]>=t)
        return max(0,K[j]-h)
    t0=K.index(X[0]);i,j=(t0+1)%3,(t0+2)%3;r0=r1(d);o=n=m
    rep=None
    for a,b in ((i,j),(j,i)):
        W=band(a,b,K[a]);C=band(b,t0,K[b]);A1=band(a,t0,K[a]);base=d*(W+C)+d*int(C==2*d)
        bestB=(0,0,W);oldB=0
        if W:
            for k in range(1,d+1):
                w=band(a,b,K[a]-k)
                if not w:break
                h=min(w,d-1);oldB=max(oldB,k*h+k*min(k,h)+h*int(k==d))
                h=min(w,d-2);v=k*h+k*min(k,h)+h*int(k==d)
                if v>bestB[0]:bestB=(v,k,w)
        v0=r0-base-oldB-weak(d,A1)
        o=min(o,v0)
        bestA=(0,0,0)
        for t in range(1,d):
            v=band(a,t0,K[a]-t+1)
            if not v:break
            u=min(v,d);value=t*u+u*min(t,u)+t*int(u==d)
            if value>bestA[0]:bestA=(value,t,v)
        z=r0-base-bestB[0]-bestA[0]
        if bestA[1] and z<n:
            n=z;rep=dict(shape=K,native_axes=(t0,a,b),base=r0,rank=z,A_width=bestA[2],A_columns=bestA[1],B_width=W,B_rows=bestB[1],B_nested_width=bestB[2],C_width=C)
    return o,min(o,n),rep if n<o else None

def run(dmin,dmax,short):
    t0=time.monotonic();base=rank_table();L=base;stencils=[]
    for name,V in [('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]:
        T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in V);check(T,(2,2,2));stencils.append((name,support(T,(2,2,2))))
    P={};count=0;paired=0;sample=[]
    for d in range(dmin,dmax+1):
        k=2*d;n=k+1
        lengths=tuple(range(1,min(d,short)+1))
        for w in product(lengths,repeat=3):
            U=tuple((x,x-z)for x,z in zip((k,n,n),w,strict=True));D=tuple(map(sum,U));K=tuple(sorted(D))
            if K[-1]>96:continue
            M=P.setdefault(K,[base[K],base[K],None,None])
            for G in product(*[(W,tuple(reversed(W)))for W in U]):
                for name,T in stencils:
                    V=[term(L,F,G)for F in T];a=sum(W[0]for W in V);b=sum(W[1]for W in V);count+=1
                    if a>b:paired+=1
                    if a<M[0]: M[0]=a;M[2]={'outer':name,'widths':G,'shape':D}
                    if b<M[1]: M[1]=b;M[3]={'outer':name,'widths':G,'shape':D,'repairs':[dict(term=j,**Z)for j,(x,y,Z)in enumerate(V)if Z]}
                    if a>b and b<=base[K] and len(sample)<25:sample.append((D,name,G,a,b,base[K]))
        print(d,count,paired,round(time.monotonic()-t0,1),flush=True)
    W=[dict(sorted_shape=K,old=x,new=y,gain=x-y,base=base[K],**B)for K,(x,y,A,B)in P.items()if y<x];W.sort(key=lambda z:(-z['gain'],z['sorted_shape']))
    J=dict(d=(dmin,dmax),tail_max=short,total_placements=count,formats=len(P),same_stencil_improvements=paired,strict=len(W),results=W,sample=sample,secs=time.monotonic()-t0,scope='matched prior: 632-format recursive mask portfolio, additional exact triple-incidence Winograd seeds, all same-palette wider one-column A plus B-rectangle controls')
    (HERE/f'B-E35-JOINT-RECTANGULAR-OUTER-{dmin}-{dmax}-{short}-cap96.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('results','sample')else v[:8]for k,v in J.items()},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
