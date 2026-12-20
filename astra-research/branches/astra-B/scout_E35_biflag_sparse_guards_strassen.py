"""Exact nonuniform per-coordinate sparse-guard embeddings in the 2³ palette."""
from functools import lru_cache
from itertools import product,combinations_with_replacement
from pathlib import Path
import json,time,sys
from regroup_E35_band_matched import leaves,HERE
from scout_E35_three_band_outer_patterns import support,check,RULES,winograd_certificate

def run(cap=96):
    R=leaves();sources=[('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]
    seeds=[]
    for p in HERE.glob('*_Q_B-E35-OPPOSITE-BIFLAG-VWW-NONLOCAL-*-certificate.json'):
        J=json.loads(p.read_bytes());n=J['shape'][0];m,l=len(J['V']),len(J['W'])
        if J.get('overlap')or len(J['masks'][0])!=4*m*l+2*m:continue
        seeds.append(dict(n=n,m=m,l=l,rank=J['new_rank'],archive=p.name))
    print('seeds',seeds,flush=True)
    byshape={};close={};pos=0;total=0;tm=time.monotonic()
    P=tuple(product((1,2,3),repeat=3))
    def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
    def scale(p,n):return tuple(x*n for x in p)
    for name,T0 in sources:
        T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T0);check(T,(2,2,2));G=support(T,(2,2,2))
        inc=[tuple((sum(1<<a for a in {i for i,j in F[k]}),sum(1<<b for b in {j for i,j in F[k-1]}))for k in range(3))for F in G]
        def vec(X):
            return (*[x.bit_count()for x in X],*[int(bool(a&x)and bool(b&x))for U in inc for x,(a,b)in zip(X,U,strict=True)])
        def nog(F,k,a,b):
            return not any((a>>i)&(b>>j)&1 for i,j in F[k])
        Wv={U:vec(U)for U in P};R0=vec((3,3,3));seen=set();cases=0
        for W0 in P:
            V0=[];V1=[]
            for U in P:
                m0=0;m1=0
                for i,F in enumerate(G):
                    if not all(nog(F,k,U[k],U[(k+1)%3])for k in range(3)):continue
                    if all(nog(F,k,U[k],W0[(k+1)%3])for k in range(3)):m0|=1<<i
                    if all(nog(F,k,W0[k],U[(k+1)%3])for k in range(3)):m1|=1<<i
                if m0:V0.append((U,Wv[U],m0))
                if m1:V1.append((U,Wv[U],m1))
            for J in seeds:
                n,m,l=J['n'],J['m'],J['l'];b=n-2*m-2*l
                if b<=0:continue
                for k in range(len(G)):
                    X0=[(p,u,z)for p,u,z in V0 if (z>>k)&1];X1=[(p,u,z)for p,u,z in V1 if (z>>k)&1]
                    if not X0 or not X1:continue
                    def summarize(V):
                        Q={}
                        for W in combinations_with_replacement(V,m):
                            X=(0,)*len(R0);Y=(1<<len(G))-1
                            for q,v,b in W:X=add(X,v);Y&=b
                            Q.setdefault((X,Y),tuple(p for p,v,z in W))
                        return [(v,z,p)for (v,z),p in Q.items()]
                    Ua,Ub=summarize(X0),summarize(X1);F0=add(scale(Wv[W0],2*l),scale(R0,b))
                    for (x,a,xx),(y,b0,yy)in product(Ua,Ub):
                        U=add(F0,add(x,y));s=U[:3]
                        if max(s)>cap:continue
                        c=(J['archive'],U,a&b0)
                        if c in seen:continue
                        seen.add(c);cases+=1;total+=1
                        D=[U[i:i+3]for i in range(3,len(U),3)];old=[0 if not min(p)else R[tuple(sorted(p))]for p in D];new=[min(r,J['rank'])if (a&b0)>>k&1 else r for k,r in enumerate(old)];r0,r1=sum(old),sum(new)
                        if r1>=r0:continue
                        pos+=1
                        t=tuple(sorted(s));X=byshape.setdefault(t,[R[t],R[t],None]);X[0]=min(X[0],r0)
                        row=dict(shape=s,source=name,Vrow_singletons=xx,Vcol_singletons=yy,Wgroup=W0,seeds=J,old_leaves=old,new_leaves=new,physical_leaf_dims=D,changed=[k for k in range(len(G))if new[k]<old[k]])
                        g=R[t]-r1
                        if t not in close or close[t][0]<g:close[t]=(g,r1,row)
                        if r1<X[1]:X[1]=r1;X[2]=row
        print(name,cases,time.monotonic()-tm,flush=True)
    out=sorted((dict(shape0=t,rank=n,previous=o,gain=o-n,**W)for t,(o,n,W)in byshape.items()if W and n<o),key=lambda q:-q['gain'])
    J=dict(cap=cap,tested=total,same_stencil_gains=pos,strict=len(out),wins=out,closest=sorted(close.values(),key=lambda z:-z[0])[:35],seconds=time.monotonic()-tm,scope='complete Strassen/Winograd two-label layouts, one chosen VWW physical seed with sparse guards; choices for each diagonal guard coordinate independently optimized; lifting proof requires same injections per original label')
    Path(f'B-E35-OPPOSITE-BIFLAG-SPARSE-GUARD-OUTER-cap{cap}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('wins','closest')else v[:4]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96)
