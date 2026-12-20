"""Scoped same-stencil output Ferrers pricing, including physical B nesting."""
from pathlib import Path
from itertools import product, permutations
from fractions import Fraction as F
import json,time,sys
from E35_odd_Cstar_ferrers_price import plan,old_geometric,guillotine,r1
from scout_E35_one_defect_C_only_triangle_outer import plan as old_pair_plan
import scout_E35_one_defect_C_only_triangle_outer as oldsc
from scout_E35_paired_cubic_palette import candidate
from scout_even_LITA_shared_star_outer import rank_even,leaves,HERE,E,RULES,winograd_certificate,ROOT,read,check,support
from scout_E35_double_staircase_outer_palette import fields

_oldmemo={}
def geo_old(L,X,H,B):
    key=(H,B);out=_oldmemo.get(key)
    if out is not None:return out
    n=X[-1];d=n//2
    O=min(guillotine(L,n,H,n,n-1),old_geometric(d,H)[0])
    for k,W in enumerate(B,1):
        if W<=0:break
        z=min(d,W-1);m0=min(k,d-1)
        O=min(O,r1(d)-d*k-z*m0-z*min(z,m0)-m0*int(z==d))
        for w0 in set(H):
            if w0<1:continue
            kc=sum(h>=w0 for h in H);k0=min(k,kc)
            if k0<=0:continue
            o,Q=old_pair_plan(d,(w0,z+1,k0),6,L[X]);O=min(O,o,Q[0] if Q else o)
    _oldmemo[key]=O
    return O

def term(L,V,U):
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[i-1]))for i in range(3));X=tuple(sorted(K));old=L[X];best=old;R=None
    n=X[-1];d=n//2
    if n%2==0 or d<5 or X!=(n-1,n,n):return old,best,None
    s=K.index(n-1)
    def band(k,j,t):
        if j==(k+1)%3:return max(0,K[j]-max(U[j][b]for a,b in V[k]if U[k][a]>=t))
        return max(0,K[j]-max(U[j][a]for a,b in V[j]if U[k][b]>=t))
    for c in range(3):
        if c==s:continue
        a=3-c-s
        H=tuple(band(c,s,k)for k in range(n,0,-1));B=tuple(band(c,a,k)for k in range(n,0,-1))
        if H[0]<6:continue
        P=plan(d,H,False)
        if not P:continue
        O=geo_old(L,X,H,B)
        for sub in ('ferrers','hybrid','gamma0'):
            _,W=candidate(V,U,sub)
            if W:O=min(O,W['rank'])
        old=min(old,O)
        if P['rank']<best:best=P['rank'];R=dict(P,axes=(s,a,c),leaf=K,b_width=0,b_rows=0)
        for k in range(1,min(n,sum(b>0 for b in B))+1):
            W=B[k-1]
            for z in (0,min(d,W-1)):
                m=min(k-1,d-1)
                b0=d*k+z*m+z*min(z,m)+m*int(z==d)-min(z,m,len(P['diagonals']))
                if P['rank']-b0<best:
                    best=P['rank']-b0;R=dict(P,rank=best,C_only=P['rank'],axes=(s,a,c),leaf=K,b_width=k,b_rows=z,B_rebate=b0)
    return old,min(old,best),R if best<old else None

def run(cap=96,nsrc=12):
    global L
    sec=time.monotonic();L=leaves();oldsc.L=L
    base=dict(L)
    paths=(HERE/'B-E35-ODD-C-ONLY-TRIANGLE-OUTER-ONE-DEFECT-cap96-sources7-wide-v2.json',HERE/'B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json',HERE/'B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json',HERE/'B-E35-C-FERRERS-PALETTE-cap96-budget4-fullmatched.json',HERE/'B-E35-A-C-BIAGGREGATE-OUTER-PALETTE-cap96.json')
    seeds={}
    for path in paths:
        H=json.loads(path.read_bytes())
        for W in H.get('results',H.get('wins',[])):
            K=tuple(sorted(W.get('sorted_shape',W.get('shape'))));base[K]=min(base[K],W.get('rank',W.get('new')))
            if 'outer'in W and 'widths'in W:seeds.setdefault(W['outer'],[]).append(tuple(map(tuple,W['widths'])))
    S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text())
    lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    chosen=list(dict.fromkeys([*[s['file']for s in S[:nsrc]],*seeds]))[:nsrc+4]
    seen={};cases=loc=eligible=0
    for ix,f in enumerate(chosen):
        Q=tuple(next(s['shape']for s in S if s['file']==f))
        if max(Q)>5 or max(Q)<=2 or min(Q)<2:continue
        if f in ('Strassen','Winograd'):
            T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
        else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
        check(T,Q);G=support(T,Q);P=set(seeds.get(f,()));init=list(P)
        for U in init:
            for i,V in enumerate(U):
                for j,k in product(range(len(V)),repeat=2):
                    if j==k:continue
                    for t in (1,2,3):
                        W=list(V);W[j]+=t;W[k]-=t
                        if min(W)>0:P.add(tuple(tuple(W)if a==i else V0 for a,V0 in enumerate(U)))
        for d in range(6,cap//max(Q)//2+3):
            P.update(W for W,D in fields(Q,d,ix*722173,8) if max(D)<=cap)
        co=lc=ee=0
        print('begin',f,len(P),round(time.monotonic()-sec,1),flush=True)
        for U in sorted(P):
            D=tuple(map(sum,U));K=tuple(sorted(D))
            if max(D)>cap:continue
            co+=1;X0=[term(L,V,U)for V in G];A=sum(x for x,y,z in X0);B=sum(y for x,y,z in X0);lc+=int(A>B)
            R=seen.setdefault(K,[base[K],base[K],None]);R[0]=min(R[0],A)
            if B<R[1]:
                R[1]=B;R[2]=dict(shape=D,widths=U,stencil=f,old_stencil=A,leafs=[(x,y)for x,y,z in X0],repairs=[dict(j=i,**z)for i,(x,y,z)in enumerate(X0)if z]);ee+=1
        cases+=co;loc+=lc;eligible+=ee;print(f,co,lc,ee,round(time.monotonic()-sec,1),flush=True)
    W=sorted((dict(sorted_shape=K,control=o,rank=n,saving=o-n,**x)for K,(o,n,x) in seen.items()if x and n<o),key=lambda x:-x['saving'])
    J=dict(cap=cap,tested=cases,same_stencil_improvements=loc,frontier_updates=eligible,strict=len(W),sources=chosen,results=W,scope='same uneven exact support stencils and prices, broad pinned cap96 references, same C guillotine output partitions, old C/paired B prices; conservative constructive leaf guarantees, not physically-materialized full wrappers',seconds=time.monotonic()-sec)
    Path(f'B-E35-ODD-CSTAR-FERRERS-OUTER-cap{cap}-sources{nsrc}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 12)
