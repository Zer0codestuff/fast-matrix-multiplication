"""Fast same-stencil comparison of the cubic face-pair leaf against all even linear-star prices."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import comb
import sys,json,time
from scout_even_LITA_shared_star_outer import rank_even,rebate,leaves,HERE,E,RULES,winograd_certificate,ROOT,read,check,support
from scout_even_LITA_shared_star_outer_fast import profiles
from E35_even_star_tradeoff import candidates
from E35_even_triangle_star_joint_price import choose
JOINT='--joint' in sys.argv


def inspect(n,B,g):
    d=n//2;has=[bool(g>>i&1)for i in range(3)];K=[rebate(d,B[i],B[(i+1)%3])[1]if has[i] else 0 for i in range(3)];old=sum(max(z[0]for z in candidates(d,K[i],B[(i+1)%3])if z[2]!='zero-sum' or K[(i+1)%3]<d)for i in range(3)if has[i]);new=0;take=None
    for i in range(3):
        if not(has[i] and has[(i-1)%3]):continue
        s=min(B[i]//2,B[(i+1)%3],B[(i-1)%3],d-1)
        if s<3:continue
        if JOINT:
            z=choose(d,B[i],B[(i+1)%3],B[(i-1)%3]);v=z['score']if z else 0
        else:z=None;v=6*s*s-2*s+2*comb(s,3)
        if v>new:new=v;take=(i,s,v,z)
    return old,max(old,new),take if new>old else None

def run(nseed=10):
    t0=time.monotonic();L=leaves();base=dict(L);srcs=HERE/'B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json';Y=json.loads(srcs.read_text());J=json.loads((HERE/'B-EVEN-LITA-SHARED-STAR-MASK-OUTER-cap96-cross2.json').read_text());S0={x['file']:tuple(x['shape'])for x in json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text())};
    for X in [*Y['results'],*J['results']]:
        h=tuple(X['sorted_shape']);base[h]=min(X['rank'],base[h])
    for name in ('B-EVEN-36x47x45-STAR-EXACT-INVENTORY.json','B-EVEN-54x71x67-STAR-EXACT-INVENTORY.json'):
        for A in json.loads((HERE/name).read_text()):
            h=tuple(sorted(A['shape']));base[h]=min(base[h],A['new'])
    lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    chosen=list(dict.fromkeys(['Strassen','Winograd',*(x['outer']for x in Y['results']if x['outer'] in lib)]))[:nseed];C={};tests=0;good=0;nprofile=0;eq=0
    for f in chosen:
        a0=tests;b0=good;Q=S0[f]
        if f in ('Strassen','Winograd'):
            T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
        else:T=tuple(tuple(tuple(F(str(v))for v in V)for V in W)for W in read(Q,lib[f]))
        check(T,Q);T=support(T,Q);U,_=profiles(T,Q);nprofile+=len(U)
        for d in range(4,96//(2*max(Q))+4):
            n=2*d;r0=rank_even(n);full=L[(n,n,n)];l=sorted({*range(1,min(d,10)+1),max(1,d//2),max(1,d-2),d,d+1,d+2,d+max(2,d//4),min(n-1,3*d//2),min(n-1,2*d-3)}) if max(Q)==2 else sorted({1,2,max(1,d//3),max(1,d//2),d,d+1,min(n-1,3*d//2)})
            for B in product(l,repeat=3):
                lo=tuple(n-k for k in B);Q0=[L[tuple(sorted(n if g>>i&1 else lo[i]for i in range(3)))]for g in range(8)];h0=[];h1=[];Q1=[]
                for g in range(8):
                    a,b,t=inspect(n,B,g);h0.append(max(0,full-r0+a));h1.append(max(0,full-r0+b));Q1.append(t)
                for (counts,hist,holes),H in U.items():
                    D=tuple(q*n-(q-o)*u for q,o,u in zip(Q,counts,B,strict=True));S=tuple(sorted(D))
                    if max(D)>96:continue
                    b=sum(a*z for a,z in zip(Q0,hist,strict=True));old=b-sum(a*z for a,z in zip(h0,holes,strict=True));new=b-sum(a*z for a,z in zip(h1,holes,strict=True));tests+=1;good+=int(new<old);rr=base[S];X=C.setdefault(S,[rr,rr,None]);X[0]=min(X[0],old)
                    if new<X[1]:
                        X[1]=new
                        if old==new:X[2]=None;continue
                        W=tuple(tuple(n-int(not(H[a]>>j&1))*B[a]for j in range(q))for a,q in enumerate(Q))
                        X[2]=dict(shape=D,widths=W,outer=f,stencil_control=old,parts=[(g,q,holes[g])for g,q in enumerate(Q1)if q and holes[g]])
        print(f,'profiles',len(U),'cases',tests-a0,'local gains',good-b0,'seconds',round(time.monotonic()-t0,2),flush=True)
    R=[]
    for S,(a,b,q)in C.items():
        if b<a and q:R.append(dict(sorted_shape=S,old=a,rank=b,gain=a-b,**q))
    R.sort(key=lambda z:(-z['gain'],z['sorted_shape']));D=dict(sources=chosen,cases=tests,profiles=nprofile,leaf_price_gain_cases=good,shapes=len(C),strict=len(R),results=R,source_controls=str(srcs.name),source_controls_processed=Y['completed_sources'],scope='paired cubic masked leaf charged only after stronger per-term even rectangle/lower-star control; same complete two-level placements on sampled widths, plus broad pooled tables F05/D and exact previous improvements',seconds=time.monotonic()-t0)
    (HERE/(f'B-EVEN-TRIANGLE-CUBIC-OUTER-{nseed}'+('-JOINT' if JOINT else '')+'.json')).write_text(json.dumps(D,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in D.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 10)
