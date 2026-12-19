"""Full-lower C anchor/B flow propagated through the same verified outer palette."""
from functools import lru_cache
from pathlib import Path
from fractions import Fraction as F
import json,sys,time
from scout_E35_A_C_biaggregate_outer import term as pterm,support,r1,RULES,winograd_certificate,rank_table,HERE,ROOT,read,check
from scout_E35_double_staircase_outer_palette import fields
from compare_B_mask_projection_fixedpoint import close
from E35_joint_C_B_deadline_flow import optimal_full_anchor

@lru_cache(maxsize=6000)
def price(d,B,q):return optimal_full_anchor(d,B,(d,)*q)

def prep(V,U):
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K));R=[]
    if X[-1]%2==0 or X[0]<10 or not X[0]+1==X[1]==X[2]:return K,R
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][b]for a,b in V[k]if U[k][a]>=t)
        else:h=max(U[j][a]for a,b in V[j]if U[k][b]>=t)
        return max(0,K[j]-h)
    d=X[-1]//2;s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3
    for a,b in ((i,j),(j,i)):
        w=band(a,b,K[a]);q=sum(band(b,s,K[b]-j)>=d for j in range(K[b]))
        if q<2:continue
        B=tuple(min(d,band(b,a,K[b]-j)-1)for j in range(w))
        assert all(0<=v<=d for v in B)
        R.append((d,s,a,b,q,B))
    return K,R

def term(L,V,U,K,R):
    p,q,Q=pterm(L,V,U);r=q;repair=None
    for d,s,a,b,n,B in R:
        c=min(d-1,n-2);pure=r1(d)-d-(2*d+2)-c*(3*d+2)+int(c==d-1)
        q=min(q,pure)
        if not B:continue
        v,plan,j=price(d,B,n);cur=r1(d)-d*(len(B)+1)-v
        if cur<r:r=cur;repair=dict(leaf=K,native_axes=(s,a,b),d=d,C_width=d,C_rows=n,B_heights=B,anchor_position=j,flow_assignment=plan,rank=cur)
    return q,min(q,r),repair if r<q else None

def target_widths(G,Q,cap=96):
    """Choose one high block per axis witnessed in both neighboring factors."""
    H=set()
    for V in G:
        E=[set(a for a,b in V[i])&set(b for a,b in V[(i+2)%3])for i in range(3)]
        V=list(map(set,V))
        for high in __import__('itertools').product(*E):
            Fm=[(high[i],high[(i+1)%3])not in V[i]for i in range(3)]
            for s in range(3):
                for b in ((s+1)%3,(s+2)%3):
                    a=3-b-s
                    if not(Fm[b] and Fm[(b+2)%3]):continue
                    H.add((tuple(high),s,a,b))
    A=set()
    for h,s,a,b in H:
      for d in range(5,25):
        n=2*d+1
        for sl,al,bl in ((d,n-1,n-2),(d,d+1,d+1),(d,d+1,d-1),(d,d-1,d+1),(d,d-1,d-1),(d-1,d+1,d-1),(d,n-2,d-1),(d,d-1,n-2)):
            L=[0]*3;K=[n]*3;K[s]-=1;L[s]=sl;L[a]=al;L[b]=bl
            if max(K[i]+(Q[i]-1)*L[i]for i in range(3))>cap:continue
            A.add(tuple(tuple(K[i]if i0==h[i]else L[i]for i0 in range(Q[i]))for i in range(3)))
    return A,len(H)

def run(budget=8,focus=False):
    t0=time.monotonic();L=rank_table();S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    J=[json.loads((HERE/f).read_text())for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json','B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json')]
    seeds=[]
    for W in J:
        for k,r,p in W['all_same_stencil_old_updates']:k=tuple(k);L[k]=min(L[k],r)
        for P in W['wins']:
            k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new']);seeds.append((P['outer'],tuple(map(tuple,P['widths']))))
    for N in json.loads((HERE/'B-E35-C-LOWER-EXACT-LEAF-INVENTORY.json').read_text()):
        k=tuple(sorted(N.get('sorted_shape',N.get('shape',[]))));r=N.get('new',N.get('rank'));
        if len(k)==3 and k in L and isinstance(r,int):L[k]=min(L[k],r)
    L=close(L);base={};total=elig=hit=0;ok=[];local_examples=[]
    for ix,Y in enumerate(S):
        f=Y['file'];Q=tuple(Y['shape']);m=max(Q);initial=[V for ff,V in seeds if ff==f]
        if m>5:continue
        A=set(initial)
        for d in range(5,96//(2*m)+1):A.update(W for W,D in fields(Q,d,ix*722173,budget))
        if not A:continue
        if f in ('Strassen','Winograd'):
            T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
        else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
        check(T,Q);G=support(T,Q);z=e=0
        if focus:
            A,h=target_widths(G,Q)
            if not A:continue
        for W in sorted(A):
            total+=1
            X=[prep(V,W)for V in G]
            if not any(B for _,R in X for *_,B in R):continue
            elig+=1;e+=1
            D=tuple(map(sum,W));K=tuple(sorted(D));A0=base.setdefault(K,[L[K],L[K],None,None]);Y0=[term(L,V,W,K0,R)for V,(K0,R)in zip(G,X,strict=True)]
            o=sum(v[0]for v in Y0);n=sum(v[1]for v in Y0)
            if o>n:
                hit+=1;z+=1
                local_examples.append(dict(outer=f,widths=W,shape=D,prior=o,current=n,portfolio=L[K],leaves=[dict(term=j,**z)for j,(x,y,z)in enumerate(Y0)if z]))
            if o<A0[0]:A0[0]=o;A0[2]=dict(outer=f,widths=W,shape=D)
            if n<A0[1]:A0[1]=n;A0[3]=dict(outer=f,widths=W,shape=D,repairs=[dict(term=j,**z)for j,(x,y,z)in enumerate(Y0)if z])
        ok.append((f,len(A),e,z))
        if e:print(f,len(A),e,z,total,elig,hit,round(time.monotonic()-t0,1),flush=True)
    V=[dict(sorted_shape=K,old=o,new=n,gain=o-n,**W)for K,(o,n,P,W)in base.items()if n<o];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
    local_examples.sort(key=lambda t:(t['current']-t['prior'],t['current']-t['portfolio']))
    J0=dict(placements=total,eligible=elig,formats=len(base),same_stencil_local_gains=hit,strict=len(V),wins=V,examples=local_examples[:24],verified_sources=ok,seconds=time.monotonic()-t0,scope='matched same old relaxed/triple/column aggregate and pure C-anchor standalone pricing; no global claim; exact local uniform full-lower anchor with B row staircase')
    (HERE/(f'B-E35-FULL-LOWER-ANCHOR-OUTER-cap96-budget{budget}'+('-targeted.json'if focus else '.json'))).write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k not in ('wins','verified_sources','examples')else v[:3]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 8,'--targeted' in sys.argv[2:])
