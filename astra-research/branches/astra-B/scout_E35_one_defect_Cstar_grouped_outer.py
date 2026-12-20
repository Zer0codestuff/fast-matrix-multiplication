"""Price C-star specialization in genuinely ragged same-A merged leaves."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from math import comb
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from compare_E35_ragged_band_lift import e35_two

def r1(d):
    n=2*d
    return (n**3+9*n*n+17*n+12)//3+4*d*d+8*d-2
def r2(d):return r1(d)-2*d*d-4*d-1

def price(d,bands,w,full,L):
    n=2*d;N=n+1;k=sum(bands)
    if not k:return full,None
    lower=L[tuple(sorted((n,N,N-k)))]+L[tuple(sorted((n-w,N,k)))] if k<N and w<n else full
    old=min(full,r1(d)-d*w,lower)
    best=old;P=None
    for s in range(3,min(k-1,d-2,w//2)+1):
        p=min(d-s,w-2*s);v=r1(d)-d*(w+int(w==n))-s-s*p-s*int(p>0)-4*s*(s-1)-s+2-2*comb(s,3)
        if v<best:P=(s,w,k);best=v
    return old,(best,P)

def run(cap=64,source_limit=0):
    t0=time.monotonic();L=leaves();base=dict(L);J=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text());S=J['sources']
    for P in [J['wins'],json.loads((E/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json').read_text())['largest']]:
        for x in P:t=tuple(sorted(x['dims']));base[t]=min(base[t],x['rank'])
    for p in (HERE/'B-E35-ODD-C-ONLY-TRIANGLE-OUTER-ONE-DEFECT-cap96-sources7-wide-v2.json',HERE/'B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json'):
        for x in json.loads(p.read_bytes())['results']:
            t=tuple(x['sorted_shape']);base[t]=min(base[t],x['rank'])
    where={};seen=set();profiled=pr=cnt=hits=0
    for uid,W in enumerate(S):
        Q=tuple(W['shape']);idxg=W['groups']
        if not idxg or max(Q)>5 or uid>source_limit>0:continue
        for axis in (0,1,2):
            G=[tuple(j)for k,j in idxg if k==axis and len(j)<=4];ranks=set(map(len,G))
            if not G:continue
            ro=tuple((axis+j)%3 for j in range(3));d0=tuple(Q[i]for i in ro);name=(W['file'],d0,tuple(G),axis)
            if name in seen:continue
            seen.add(name);A=[tuple(tuple(z[i])for i in ro)for z in W['masks']]
            sets=[]
            for j,n in enumerate(d0):
                P=[]
                for h in range(1,(1<<n)):
                    U=sum(1<<l for l,N0 in enumerate(A)if N0[j][0]&h and N0[j][1]&h)
                    P.append((h,h.bit_count(),U))
                sets.append(P)
            C={}
            for (ha,pa,xa),(hb,pb,xb),(hc,pc,xc)in product(*sets):
                # K joined unequal only if the two classes both appear; no
                # C-only width difference without mixed native I extents.
                Arr=[]
                for j,F in enumerate(G):
                    H0=tuple(t for t in F if xa>>t&1);H1=tuple(t for t in F if xb>>t&1);H2=tuple(t for t in F if xc>>t&1)
                    if not H0 or len(H0)==len(F)or not H1:continue
                    Arr.append((j,len(F),len(H2),len(F)-len(H0),len(set(H0)|set(H2))-len(H0)))
                if not Arr:continue
                k=(pa,pb,pc,xa,xb,xc);C.setdefault(k,((ha,hb,hc),tuple(Arr)))
            profiled+=len(C)
            ds=tuple(range(5,min((cap+8)//(2*min(d0))+1,15)))
            for (pa,pb,pc,xa,xb,xc),(mask,Arr)in C.items():
                for d in ds:
                    a=2*d;b=a+1
                    for ln in ranks:
                        q,r=divmod(b,ln)
                        if q<3:continue
                        for span in (q,q-1) if r==0 else (q,):
                            if span<3:continue
                            admiss=[(j,g,h,c,e)for j,g,h,c,e in Arr if g==ln and g*span+h==b]
                            if not admiss:continue
                            for wi in sorted({6,8,10,d}):
                                if wi>=a:continue
                                for wj in (1,4):
                                    if not 0<wj<b:continue
                                    shape=(d0[0]*a-(d0[0]-pa)*wi,d0[1]*b-(d0[1]-pb)*wj,d0[2]*span+pc)
                                    if min(shape)<1 or max(shape)>cap:continue
                                    h0=tuple(sorted(shape));cnt+=1
                                    ex=[(a if xa>>j&1 else a-wi,b if xb>>j&1 else b-wj,span+(xc>>j&1))for j in range(len(A))]
                                    C0=[L[tuple(sorted(x))]for x in ex];score=sum(C0)
                                    H=[];oldp=[];newp=[]
                                    for j,F in enumerate(G):
                                        K=(max(ex[t][0]for t in F),max(ex[t][1]for t in F),sum(ex[t][2]for t in F));q0=tuple(sorted(K));old=L.get(q0,10**18)
                                        if q0==(a,a,b):
                                            p0=K.index(b);w0=sum(ex[t][2]for t in F if ex[t][p0]<b)
                                            if p0<2 and w0:old=min(old,r2(d)-d*w0)
                                        v,P=old,None
                                        if K==(a,b,b):
                                            band=[ex[t][2]for t in F if ex[t][0]<a]
                                            if band:
                                                old,Z=price(d,band,wi,old,L);v,P=Z if Z else (old,None)
                                        p0=sum(C0[t]for t in F)
                                        if p0>v:H.append(F);oldp.append(max(0,p0-old));newp.append(p0-v)
                                        if P:pr+=1
                                    if not H or not any(a<b for a,b in zip(oldp,newp)):continue
                                    if score-sum(newp)>=min(base[h0],where.get(h0,[base[h0],base[h0]])[1]):continue
                                    blocks={}
                                    for i,F in enumerate(H):
                                        root=i
                                        touching=[j for j,(V,U) in blocks.items() if not V.isdisjoint(F)]
                                        V0=set(F);U0=[i]
                                        for j in touching:
                                            V,U=blocks.pop(j);V0.update(V);U0.extend(U)
                                        blocks[root]=(V0,U0)
                                    def pack(P):
                                        v,ix=0,[]
                                        for _,S0 in blocks.values():
                                            S=[j for j in S0 if P[j]>0]
                                            MM=[sum(1<<j for j in H[i]) for i in S]
                                            @lru_cache(None)
                                            def dp(i,V):
                                                if i==len(S):return 0,()
                                                a0,U=dp(i+1,V)
                                                if V&MM[i]:return a0,U
                                                b0,V0=dp(i+1,V|MM[i])
                                                return (b0+P[S[i]],(S[i],*V0)) if b0+P[S[i]]>a0 else (a0,U)
                                            q,J0=dp(0,0);v+=q;ix.extend(J0)
                                        return v,ix
                                    q0,Ca=pack(oldp);q1,Cb=pack(newp);A0=score-q0;B0=score-q1
                                    st=where.setdefault(h0,[base[h0],base[h0],None]);st[0]=min(st[0],A0)
                                    if B0<st[1]:st[1]=B0;st[2]=dict(shape=shape,native_to_outer=ro,stencil=W['file'],source_id=uid,old_stencil=A0,highs=mask,low=(a-wi,b-wj,span),high=(a,b,span+1),groups=[(H[t],oldp[t],newp[t])for t in Cb]);hits+=1
        if uid%20==0:print(uid,cnt,profiled,pr,hits,round(time.monotonic()-t0,2),flush=True)
    Z=sorted((dict(sorted_shape=k,old=o,new=n,gain=o-n,**W)for k,(o,n,W)in where.items()if n<o and W),key=lambda j:-j['gain'])
    R=dict(cap=cap,tested=cnt,profiles=profiled,qualifying_masked_groups=pr,strict=len(Z),source_traces=len(seen),candidate_updates=hits,results=Z,seconds=time.monotonic()-t0,scope='same source same unbalanced coordinate placement, same disjoint coalitions and existing full-format controls; each masked joined leaf uses real absent C band within common-A group and constructive one-defect proof')
    Path(f'B-E35-CSTAR-ONE-DEFECT-RAGGED-GROUPED-CAP{cap}-SOURCE{source_limit}.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in R.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 64,int(sys.argv[2])if len(sys.argv)>2 else 0)
