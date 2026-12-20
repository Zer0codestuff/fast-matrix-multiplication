"""Outer three-tail masks with two independent thin subflags per axis."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from scout_E35_three_band_outer_patterns import local,r1,check,support,read,ROOT,RULES,winograd_certificate

def run(cap=96,nsrc=24):
    L=leaves();base=dict(L);sec=time.monotonic();ncase=nlocal=0;seen={}
    for f in ('B-E35-ODD-C-ONLY-TRIANGLE-OUTER-ONE-DEFECT-cap96-sources7-wide-v2.json','B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json','B-E35-THREE-BAND-OUTER-PATTERNS-cap96.json','B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json'):
        J=json.loads((HERE/f).read_bytes())
        for X in J.get('results',J.get('wins',J.get('winners',[]))):
            K=tuple(sorted(X.get('shape',X.get('sorted_shape'))));base[K]=min(base[K],X.get('rank',X.get('new')))
    A=json.loads((HERE/'B-E35-THREE-BAND-OUTER-PATTERNS-cap96.json').read_bytes())['stencils']
    idx={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    chosen=A[:nsrc]
    @lru_cache(None)
    def prices(d,mx):
        r=r1(d);P=None
        for m in range(8,min(d-2,mx)+1):
            t=2*L[m,m,m]+3*m*(m-1)-16*m*(m-1)*(m-2)//6
            if r1(d)+t<r:r=r1(d)+t;P=m
        return r,P
    for f,Q,_ in chosen:
        Q=tuple(Q)
        if f in ('Strassen','Winograd'):
            O=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];O=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in O)
        else:O=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,idx[f]))
        check(O,Q);T=support(O,Q);ct=0;hit0=0
        for H in product(*(range(1,(1<<q)-1)for q in Q)):
            ids=[j for j,V in enumerate(T)if all(any(H[i]>>a&1 for a,b in V[i])and any(H[(i+1)%3]>>b&1 for a,b in V[i])and not any((H[i]>>a&1) and (H[(i+1)%3]>>b&1)for a,b in V[i])for i in range(3))]
            if not ids:continue
            for d in range(12,min(47,cap//max(h.bit_count()for h in H)//2)+1):
                r,P=prices(d,d-2)
                if P is None:continue
                for a in range(3):
                    N=tuple(2*d+int(i!=a)for i in range(3));K=tuple(sorted(N));u=[h.bit_count()for h in H];V=[];good=True
                    for n,q,h in zip(N,Q,u):
                        ma=min(int((cap-n*h)//(q-h)),n-16)
                        if ma<1:good=False;break
                        D=sorted({*range(1,min(11,ma+1)),ma,max(1,ma-1),max(1,ma-2),*[n-2*j for j in range(8,d-1)if 1<=n-2*j<=ma]})
                        V.append(D)
                    if not good:continue
                    for B in product(*V):
                        N0=tuple(a-b for a,b in zip(N,B));m=min(N0)//2;n,P=prices(d,m)
                        if P is None or n>=L[K]:continue
                        D=tuple(q*l+h*(n0-l)for q,l,h,n0 in zip(Q,B,u,N));Z=tuple(sorted(D))
                        # Strong literal-geometry split: only four macro
                        # boxes survive since two high-tail coordinates in
                        # any leg are zero. Allow the best priced same
                        # ordinary partial/strong mask path as well.
                        split=L[tuple(sorted(B))]
                        split+=sum(L[tuple(sorted(N0[k] if k==i else B[k]for k in range(3)))]for i in range(3))
                        if n>=split:continue
                        U=tuple(tuple(n0 if h>>j&1 else l for j in range(q))for l,n0,q,h in zip(B,N,Q,H))
                        pri=[local(L,G,U)[1]for G in T];control=sum(min(z,split)if j in ids else z for j,z in enumerate(pri));R=sum(min(z,split,n)if j in ids else z for j,z in enumerate(pri))
                        ct+=1;hit0+=int(R<control)
                        X=seen.setdefault(Z,[base[Z],base[Z],None]);X[0]=min(X[0],control)
                        if R<X[1]:X[1]=R;X[2]=dict(shape=D,source=f,widths=U,old_same_stencil=control,new_local=n,old_local=split,leaf=N,short_axis=a,tri_mask_terms=ids,tri_mask_depths=N0,m=P)
        ncase+=ct;nlocal+=hit0;print(f,ct,hit0,round(time.monotonic()-sec,2),flush=True)
    U=sorted((dict(sorted_shape=K,old=x,rank=y,gain=x-y,**W)for K,(x,y,W)in seen.items()if W and y<x),key=lambda j:-j['gain'])
    R=dict(cap=cap,sources=[q[0]for q in chosen],tested_positive_leaf_against_split=ncase,local_gains=nlocal,strict=len(U),results=U,seconds=time.monotonic()-sec,scope='same three physical tail corners against exact four macro-box split and pinned ordinary/strong baseline; score not a materialized outer witness')
    Path(f'B-E35-CSTAR-ALLTHIN-OUTER-MATCHED-cap{cap}-sources{nsrc}.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in R.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 24)
