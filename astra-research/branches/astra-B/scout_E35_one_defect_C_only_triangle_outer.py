"""Matched outer incidence scan for one-sided C face/edge + cohort leaves."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import sys,json,time
from scout_even_LITA_shared_star_outer import rank_even,leaves,HERE,E,RULES,winograd_certificate,ROOT,read,check,support
from scout_even_LITA_shared_star_outer_fast import profiles
from E35_even_triangle_star_joint_price import choose

@lru_cache(None)
def r0(d):
    return rank_even(2*d)+4*d*d+8*d-2
@lru_cache(None)
def plan(d,B,mask,old0):
    a=2*d;n=a+1;xc=bool(mask&4);xb=bool(mask&2)
    if not xc and not xb:return old0,None
    k,w,u=B[2],B[0],B[1]
    z=min(d,u-1) if xb else 0
    m0=min(k,d-1);m1=min(k-1,d-1)
    b0=d*k+z*m0+z*min(z,m0)+m0*int(z==d) if xb else 0
    c0=d*(w+int(w==2*d)) if xc else 0
    old=min(old0,r0(d)-b0-c0)
    # Both high masks lie in the same outer K tail, so the exact
    # unmodified rectangle split may shave both B and C dimensions.
    old=min(old,L[tuple(sorted((a,n,n-k)))]+L[tuple(sorted((a-w*xc,n-u*xb,k)))])
    if not xc:return old,None
    best=old;P=None
    for s in range(3,min(d-2,k-1,w//2)+1):
        extra=4*s*(s-1)+s-2+2*comb(s,3)
        p=min(d-s,w-2*s);co=d*w+s+s*p+s*int(p>=1)
        if w==2*d:co+=d
        bd=(d*k+z*m1+z*min(z,m1)+m1*int(z==d)-min(z,m1,s)) if xb else 0
        r=r0(d)-extra-co-bd
        if r<best:best=r;P=('one-defect-cohort',s,w,k if xb else 0,z)
    return old,(best,P)

def run(cap=96,nsrc=10):
    t0=time.monotonic();global L;L=leaves();base=dict(L);cfg=[(HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','results','sorted_shape','new'),(HERE/'B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json','results','sorted_shape','new'),(HERE/'B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json','results','shape','strong_incidence'),(E/'F44-UNIFORM-CROSS-GROUP-PORTFOLIO-cap96.json','results','shape','rank'),(HERE/'B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json','wins','sorted_shape','new'),(HERE/'B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json','results','sorted_shape','rank')]
    for fp,k,x,y in cfg:
        for W in json.loads(fp.read_bytes())[k]:D=tuple(sorted(W[x]));base[D]=min(base[D],W[y])
    J=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    chosen=list(dict.fromkeys(['Strassen','Winograd',*(x['outer']for x in json.loads(cfg[-1][0].read_text())['results']if x['outer'] in lib)]))[:nsrc]
    S=[]
    for f in chosen:
        Q=tuple(next(U['shape']for U in J if U['file']==f))
        if f in ('Strassen','Winograd'):
            T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
        else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
        check(T,Q);S.append((f,Q,support(T,Q)))
    R={};ncase=0;lwin=0;good=0;pcount=0;new_seen=0
    for f,Q,T in S:
        A,_=profiles(T,Q);pcount+=len(A);st=ncase;sw=lwin;sg=good
        for d in range(4,cap//(2*max(Q))+4):
            n=2*d;U=(n,n+1,n+1);ls=sorted({*range(1,min(d,8)+1),max(1,d//2),max(1,d-2),d,d+1,d+2,d+max(2,d//4),min(n-1,3*d//2)})
            for B in product(ls,repeat=3):
                if any(a>=b for a,b in zip(B,U)):continue
                II=[L[tuple(sorted(U[i] if g>>i&1 else U[i]-B[i]for i in range(3)))]for g in range(8)]
                pp=[plan(d,B,g,II[7])for g in range(8)];old=[II[7]-r for r,_ in pp];gain=[0 if V is None else old0-V[0]for old0,V in pp];new_seen+=int(any(gain))
                for (counts,hist,holes),H in A.items():
                    D=tuple(q*n0-(q-o)*u for q,o,u,n0 in zip(Q,counts,B,U,strict=True));K=tuple(sorted(D))
                    if max(D)>cap:continue
                    bb=sum(a*b for a,b in zip(hist,II,strict=True));u0=bb-sum(a*b for a,b in zip(holes,old,strict=True));u1=u0-sum(a*b for a,b in zip(holes,gain,strict=True));ncase+=1;lwin+=int(u1<u0)
                    B0=base[K];X=R.setdefault(K,[B0,B0,None]);X[0]=min(X[0],u0)
                    if u1<X[1]:
                        X[1]=u1
                        if u0==u1:X[2]=None;continue
                        good+=1
                        W=tuple(tuple(n0-(0 if H[i]>>h&1 else B[i])for h in range(q))for i,(q,n0)in enumerate(zip(Q,U,strict=True)))
                        X[2]=dict(outer=f,shape=D,widths=W,penalties=B,same_stencil=u0,leaf_terms=[(g,holes[g],pp[g][1])for g in range(8)if holes[g]and gain[g]])
        print(f,'cases',ncase-st,'profiles',len(A),'local',lwin-sw,'frontier_updates',good-sg,time.monotonic()-t0,flush=True)
    U=sorted((dict(sorted_shape=K,control=a,rank=b,gain=a-b,**W)for K,(a,b,W)in R.items() if b<a and W),key=lambda q:-q['gain'])
    J0=dict(cap=cap,tested=ncase,local_wins=lwin,positive_leaf_geometries=new_seen,shapes=len(R),strict=len(U),sources=chosen,profiles=pcount,results=U,seconds=time.monotonic()-t0,scope='same odd 2d×(2d+1)×(2d+1) high-leaf stencils across all sampled balanced high placements including known exact one-row cohorts, optional opposite B band, ordinary split controls of whole literal C rectangle, and pinned earlier intrinsic/masked portfolios')
    Path(f'B-E35-ODD-C-ONLY-TRIANGLE-OUTER-ONE-DEFECT-cap{cap}-sources{nsrc}-wide-v2.json').write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 10)
