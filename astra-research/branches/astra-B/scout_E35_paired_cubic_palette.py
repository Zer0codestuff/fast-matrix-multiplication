"""Uneven exact stencil matching for the paired cubic mask theorem."""
from fractions import Fraction as F
from pathlib import Path
from math import comb
from E35_lambda_ferrers_price import price as ferrers_price
from E35_lambda_cubic_hybrid_price import price as hybrid_price
import json,sys,time
from scout_E35_A_C_biaggregate_outer import term as pterm,support,r1,RULES,winograd_certificate,rank_table,HERE,ROOT,read,check
from scout_E35_double_staircase_outer_palette import fields
from compare_B_mask_projection_fixedpoint import close

def candidate(V,U,refined=False):
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K));R=None
    n=X[-1];d=n//2
    if n%2==0 or X[0]!=n-1 or d<5 or X[1]not in (n-1,n):return K,None
    c2=X[1]==n-1;base=(8*d**3+54*d*d+76*d+9)//3-4*d*(d+1)-6*d-2 if c2 else r1(d);best=base
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][b]for a,b in V[k]if U[k][a]>=t)
        else:h=max(U[j][a]for a,b in V[j]if U[k][b]>=t)
        return max(0,K[j]-h)
    opts=[(s,a,b)for s in range(3) for b in range(3)if s!=b and K[s]==n-1 and K[b]==n for a in [3-s-b]]
    for s,a,b in opts:
        q=band(a,b,K[a])if not c2 else 0
        for u in range(min(d-1,band(b,s,K[b])//2),2,-1):
            if band(b,s,K[b]-2*u+1)<2*u:continue
            ov=(u-1)*(2*u-1);D0=2*d*u+2*u*(u-1)*(u-2)+4*comb(u,3)+12*u*u-10*u-4
            if c2:D0-=ov+u+d
            if q:D0+=d*q-(u-1)*min(q-1,2*u-1)
            cur=base-D0
            if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,u=u,B_width=q,C_width=2*u,C_rows=2*u,defects=2 if c2 else 1,rank=cur)
            break
        if refined=='two-defect' and c2 and band(b,s,K[b]):
            for w in range(1,min(d-2,band(b,s,K[b]))+1):
              H=min(2*d-1,sum(band(b,s,j)>=w for j in range(1,K[b]+1)))
              if not H:continue
              cPrice=H*w+w*min(H,2*w)
              for k in range(min(d-4,band(s,a,K[s])), -1,-1):
                W0=min(d-1,band(s,a,K[s]-k+1))if k else 0
                if W0<k:continue
                share=min(k,w);cur=base-cPrice-k*(3*W0-1)+share
                if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,C_width=w,C_rows=H,A_width=W0,A_rows=k,shared=share,defects=2,rank=cur,new_mask='two-defect-F66-A-lambda')
        if refined and not c2:
            if refined=='gamma0':
                for u0 in range(3,min(d-1,band(b,s,K[b])//2)+1):
                    if band(b,s,K[b]-u0+1)<2*u0:continue
                    gain=2*d*u0+2*comb(u0,3)+3*u0*u0-4*u0-1-int(u0==d-1)
                    if q:gain+=d*q-(u0-1)*min(q-1,u0-1)
                    cur=base-gain
                    if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,u=u0,B_width=q,C_width=2*u0,C_rows=u0,defects=1,rank=cur,new_mask='gamma0-lower-cubic')
            if refined=='hybrid':
                for w0 in range(6,min(2*d,band(b,s,K[b]))+1):
                    h0=sum(band(b,s,j)>=w0 for j in range(1,K[b]+1))
                    for u0 in range(3,min(d-1,h0//2,w0//2)+1):
                        Q0=hybrid_price(d,u0,h0,w0);cur=base-Q0['rebate']
                        if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,u=u0,B_width=0,C_width=Q0['guaranteed_width'],C_rows=Q0['guaranteed_height'],defects=1,rank=cur,new_mask='hybrid-cubic-lambda',hybrid=Q0)
            if refined=='ferrers' and band(b,s,K[b]):
                W0=tuple(band(b,s,j)for j in range(1,K[b]+1));F0=ferrers_price(d,W0)
                if F0:
                    cur=base-F0['rebate']
                    if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,B_width=0,C_width=max(W0),C_rows=sum(v>0 for v in W0),defects=1,rank=cur,new_mask='lambda-ferrers',ferrers_widths=W0,ferrers=F0)
            # Paired wide form only needs the same suffix on both masks.
            if q>=9 and band(b,s,K[b]-q+1)>=6:
                delta=d*(q+6)+89+6*((q-9)//2);cur=base-delta
                if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,u=3,B_width=q,C_width=6,C_rows=q,defects=1,rank=cur,new_mask='wide-paired')
            for w in range(1,min(d-1,band(b,s,K[b]))+1):
                height=sum(band(b,s,j)>=w for j in range(1,K[b]+1))
                H=min(2*d-1,height)
                if H<1:continue
                delta=2*H*w+(w-1)*min(H,2*w)-2*(w==d-1);cur=base-delta
                if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,u=-1,B_width=0,C_width=w,C_rows=H,defects=1,rank=cur,new_mask='lambda-only-rect')
                W=min(q,height);T=d-1 if W==2*d+1 else min(d-2,(W-2)//2)
                if T>=w:
                    delta=d*W+(2*T+1)*w+2*w*w-2*(w==d-1);cur=base-delta
                    if cur<best:best=cur;R=dict(leaf=K,native_axes=(s,a,b),d=d,u=T,B_width=W,C_width=w,C_rows=W,defects=1,rank=cur,new_mask='lambda-only-plus-B')
    return K,R

def two_defect_old(V,U):
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    n=X[-1];d=n//2
    if n%2==0 or X[:2]!=(n-1,n-1) or d<5:return None
    base=(8*d**3+54*d*d+76*d+9)//3-4*d*(d+1)-6*d-2;b=K.index(n);best=0
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][y]for x,y in V[k]if U[k][x]>=t)
        else:h=max(U[j][x]for x,y in V[j]if U[k][y]>=t)
        return max(0,K[j]-h)
    for s in range(3):
      if s==b:continue
      a=3-b-s;C=band(b,s,K[b]);U0=band(b,a,K[b]);best=max(best,d*C)
      for w in range(1,min(d-2,C)+1):
        H=min(2*d-1,sum(band(b,s,j)>=w for j in range(1,K[b]+1)));best=max(best,H*w+w*min(H,2*w))
      for k in range(1,min(d-4,band(s,a,K[s]))+1):
        W=band(s,a,K[s]-k+1)
        for w in range(k,W+1):
            stars=k*(3*w-1)+(k if w==d-1 else 0)if w<d else k*(3*d+1)+int(w>=d+1)
            best=max(best,stars)
            for v in range(1,C+1):
                h=min(k,v) # both fixed suffixes; do not fictitiously disjoin
                n0=stars+d*v-h*(w-1+int(w==d-1)if w<d else d)
                if w<d and U0>w:
                    u=U0-w;n0+=2*min(u,d)+int(u>=d)
                best=max(best,n0)
    return K,base-best

def run(budget=4,refined=False,fullmatch=False):
 t0=time.monotonic();L=rank_table();S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
 seeds=[]
 for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json','B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json','B-E35-PARTIAL-ANCHOR-OUTER-cap96-perturb1-upper.json'):
    J=json.loads((HERE/f).read_text())
    for k,r,p in J.get('all_same_stencil_old_updates',[]):k=tuple(k);L[k]=min(L[k],r)
    for P in J['wins']:k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new']);seeds.append((P['outer'],tuple(map(tuple,P['widths']))))
 for f in ('B-E35-UNIFORM-UPPER-ANCHOR-CLOSURE-cap96.json','B-E35-UNIFORM-TRI-SENTINEL-CLOSURE-cap96.json','B-E35-PAIRED-CUBIC-UNIFORM-CLOSURE-cap96.json'):
    J=json.loads((HERE/f).read_text())
    for P in J['recipes']:
        k=tuple(P['shape'])
        if 'PAIRED-CUBIC' not in f:L[k]=min(L[k],P['new'])
        z=P['recipe'];seeds.append((z['stencil'],tuple(map(tuple,z['widths']))))
 L=close(L);base={};count=elig=hit=0;ok=[]
 for ix,Y in enumerate(S):
    f=Y['file'];Q=tuple(Y['shape']);m=max(Q);initial=[V for ff,V in seeds if ff==f]
    if m>5:continue
    A=set(initial)
    for W in initial:
      for i,w in enumerate(W):
       for x in range(len(w)):
        for y in range(x):
         for p in(-2,-1,1,2):
            v=list(w);v[x]+=p;v[y]-=p
            if min(v)>0:A.add(tuple(tuple(v)if j==i else a for j,a in enumerate(W)))
    for d in range(5,96//(2*m)+1):A.update(W for W,D in fields(Q,d,ix*722173,budget))
    if not A:continue
    if f in ('Strassen','Winograd'):
       T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
    else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
    check(T,Q);G=support(T,Q);e=z=0
    for W in sorted(A):
        count+=1;R=[candidate(V,W,refined)for V in G]
        useful=any(J and J['rank']<L[tuple(sorted(K))]for K,J in R)
        if not useful and not fullmatch:continue
        elig+=int(useful);e+=int(useful);D=tuple(map(sum,W));K=tuple(sorted(D));A0=base.setdefault(K,[L[K],L[K],None,None]);prices=[];repairs=[]
        for i,(V,(K0,J))in enumerate(zip(G,R,strict=True)):
            _,o,_=pterm(L,V,W)
            if refined:
                _,Q0=candidate(V,W,False)
                if refined in ('two-defect','hybrid','gamma0'):
                    _,Q0=candidate(V,W,True)
                    old2=two_defect_old(V,W)
                    if old2:o=min(o,old2[1])
                if Q0:o=min(o,Q0['rank'])
            n=min(o,J['rank'])if J else o;prices.append((o,n))
            if n<o:repairs.append(dict(term=i,**J))
        o=sum(a for a,b in prices);n=sum(b for a,b in prices)
        if o>n:hit+=1;z+=1
        if o<A0[0]:A0[0]=o;A0[2]=dict(outer=f,widths=W,shape=D)
        if n<A0[1]:A0[1]=n;A0[3]=dict(outer=f,widths=W,shape=D,repairs=repairs,local_prices=prices)
    ok.append((f,len(A),e,z))
    if e:print(f,len(A),e,z,count,elig,hit,round(time.monotonic()-t0,1),flush=True)
 V=[dict(sorted_shape=K,old=o,new=n,gain=o-n,**W)for K,(o,n,P,W)in base.items()if n<o];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
 O=dict(placements=count,eligible=elig,formats=len(base),same_stencil_local_gains=hit,strict=len(V),wins=V,verified_sources=ok,seconds=time.monotonic()-t0,scope=('all placements matched with the same outer palette and old and new exact leaf prices; no literature-global claim' if fullmatch else 'same older partial/upper anchor and irregular A/B/C rankings; screened only placements with a slotwise winning paired cubic lemma; complete full-shape claims still require stronger same-shape old replay'))
 (HERE/f'B-E35-C-{"GAMMA0-LOWER-CUBIC" if refined=="gamma0" else "HYBRID-CUBIC-LAMBDA" if refined=="hybrid" else "TWO-DEFECT-ALAMBDA-MATCHEDF77" if refined=="two-defect" else "FERRERS" if refined=="ferrers" else "REFINED-V3" if refined else "PAIRED-CUBIC"}-PALETTE-cap96-budget{budget}{"-fullmatched" if fullmatch else ""}.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k not in ('wins','verified_sources')else v[:4]for k,v in O.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 4,'gamma0' if '--gamma0' in sys.argv[2:] else 'hybrid' if '--hybrid' in sys.argv[2:] else 'two-defect' if '--two-defect' in sys.argv[2:] else 'ferrers' if '--ferrers' in sys.argv[2:] else '--refined' in sys.argv[2:],'--fullmatch' in sys.argv[2:])
