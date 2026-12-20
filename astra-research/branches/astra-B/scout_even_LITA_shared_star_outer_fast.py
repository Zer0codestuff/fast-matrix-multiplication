"""Matched even two-level outer scan with bit-packed per-term incidence profiles."""
from pathlib import Path
from itertools import product
import sys,json,time,random
from fractions import Fraction as F
from scout_even_LITA_shared_star_outer import rank_even,rebate,local,leaves,HERE,E,RULES,winograd_certificate,ROOT,read,check,support

def profiles(T,Q):
    n=len(T);all0=(1<<n)-1;R=[];B=[]
    for i in range(3):
        U=range(1,(1<<Q[i])-1);V=range(1,(1<<Q[(i+1)%3])-1)
        R.append({h:sum(1<<j for j,L in enumerate(T)if any(h>>a&1 for a,b in L[i])and any(h>>b&1 for a,b in L[i-1]))for h in U})
        B.append({(h,g):sum(1<<j for j,L in enumerate(T)if not any((h>>a)&(g>>b)&1 for a,b in L[i]))for h in U for g in V})
    out={};cnt=0
    for H in product(*(tuple(O)for O in R)):
        A=tuple(R[i][h]for i,h in enumerate(H));M=tuple(B[i][h,H[(i+1)%3]]for i,h in enumerate(H));full=A[0]&A[1]&A[2]
        k=[];v=[]
        for g in range(8):
            X=all0;Y=full
            for i in range(3):
                X&=A[i]if g>>i&1 else all0^A[i];Y&=M[i]if g>>i&1 else all0^M[i]
            k.append(X.bit_count());v.append(Y.bit_count())
        assert sum(k)==n and sum(v)==k[7]
        out.setdefault((tuple(h.bit_count()for h in H),tuple(k),tuple(v)),H);cnt+=1
    return out,cnt

def run(cap,maxdim=5,nsrc=0):
    t0=time.monotonic();L=leaves();base=dict(L);old_sources=[]
    cfg=[(HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','results','sorted_shape','new'),(HERE/'B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json','results','sorted_shape','new'),(HERE/'B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json','results','shape','strong_incidence'),(E/'F44-UNIFORM-CROSS-GROUP-PORTFOLIO-cap96.json','results','shape','rank'),(HERE/'B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json','wins','sorted_shape','new')]
    for p,k,sk,rk in cfg:
        A=json.loads(p.read_bytes());old_sources.append(p.name)
        for y in A[k]:s=tuple(sorted(y[sk]));base[s]=min(base[s],y[rk]);
    J=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    S=[]
    for F0 in J:
        f=F0['file'];Q=tuple(F0['shape'])
        if max(Q)>maxdim or min(Q)<=1:continue
        if f in ('Strassen','Winograd'):
            T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
        else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
        try:check(T,Q)
        except AssertionError:continue
        S.append((f,Q,support(T,Q)))
    if nsrc:S=S[:nsrc]
    comp={};ncase=0;nrat=0;nhigh=0;pilot=0;rng=random.Random(274312)
    Wf=HERE/f'B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap{cap}-outer{maxdim}-sources{nsrc or "ALL"}.json'
    def output(done):
        Y=[]
        for shape,(a,b,q) in comp.items():
            if b<a and q and q['repairs']:Y.append(dict(sorted_shape=shape,old=a,rank=b,gain=a-b,**q))
        Y.sort(key=lambda z:(-z['gain'],z['sorted_shape']));D=dict(cap=cap,tested=ncase,high_placements=nhigh,aggregated_profiles=nrat,shapes=len(comp),strict=len(Y),source_controls=old_sources,independent_arithmetic_control_checks=pilot,completed_sources=done,planned_sources=len(S),results=Y,seconds=time.monotonic()-t0,scope='matched all masks for listed outer stencils with sampled two-level width differences; includes no-tail-hole placements also in the comparator; exact per-leaf incidence grammar; F05 and D homogeneous cap96 pinned upstream.')
        Wf.write_text(json.dumps(D,indent=2)+'\n');return D
    for i,(f,Q,T) in enumerate(S,1):
        P,basecnt=profiles(T,Q);nhigh+=basecnt;nrat+=len(P);n0=ncase
        for d in range(4,cap//(2*max(Q))+3):
            n=2*d
            if max(Q)*(n-1)>cap+max(Q)*(d+2):break
            l=sorted({*range(1,min(d,8)+1),max(1,d//2),max(1,d-2),d,d+1,d+2,d+max(2,d//4),min(2*d-2,3*d//2)}) if max(Q)==2 else sorted({1,2,max(1,d//2),d,d+1,min(2*d-2,d+max(2,d//4))})
            l=[a for a in l if a<n];Z=rank_even(n);full0=L[(n,n,n)]if n<=cap else None
            if full0 is None:continue
            for B in product(l,repeat=3):
                lo=tuple(n-k for k in B);I=[L[tuple(sorted(n if g>>i&1 else lo[i]for i in range(3)))]for g in range(8)];V=[rebate(d,B[i],B[(i+1)%3])for i in range(3)];D=[max(0,full0-Z+sum(V[i][0]for i in range(3)if g>>i&1))for g in range(8)]
                for (counts,hist,holes),H in P.items():
                    shape=tuple(q*n-(q-o)*u for q,o,u in zip(Q,counts,B,strict=True));s=tuple(sorted(shape))
                    if max(shape)>cap:continue
                    bb=sum(a*b for a,b in zip(I,hist,strict=True));delta=sum(a*b for a,b in zip(D,holes,strict=True));ncase+=1
                    if rng.randrange(20000)==0:
                        W=tuple(tuple(n-int(not(H[a]>>j&1))*B[a]for j in range(q))for a,q in enumerate(Q))
                        assert bb==sum(local(L,X,W)[1]for X in T),(shape,W,f,bb);pilot+=1
                    old=base[s];A=comp.setdefault(s,[old,old,None]);A[0]=min(A[0],bb);new=bb-delta
                    if new<A[1]:
                        A[1]=new
                        if not delta:A[2]=None;continue
                        W=tuple(tuple(n-int(not(H[a]>>j&1))*B[a]for j in range(q))for a,q in enumerate(Q));r=[]
                        for j,G in enumerate(T):
                            if not all(any((H[i]>>a)&1 for a,b in G[i])and any((H[i]>>b)&1 for a,b in G[i-1])for i in range(3)):continue
                            mask=tuple((i,k,B[(i+1)%3],v)for i,(v,k)in enumerate(V)if not any((H[i]>>a)&(H[(i+1)%3]>>b)&1 for a,b in G[i]));p=Z-sum(x[-1]for x in mask)
                            if p<full0:r.append((j,dict(masks=mask,rank=p,old=full0,leaf=[n]*3)))
                        assert sum(q['old']-q['rank']for j,q in r)==delta
                        A[2]=dict(outer=f,widths=W,shape=shape,repairs=r,old_stencil=bb)
        D=output(i);print(i,f,'candidate profiles',len(P),'cases',ncase-n0,'strict',D['strict'],'top',D['results'][:1],'seconds',round(D['seconds'],2),flush=True)
    D=output(len(S));print({k:v if k!='results'else v[:8]for k,v in D.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 5,int(sys.argv[3])if len(sys.argv)>3 else 0)
