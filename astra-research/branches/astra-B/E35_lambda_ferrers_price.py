"""Constructive exact deletion price for arbitrary C Ferrers / λ-only flags."""
from bisect import bisect_right
from functools import cache

@cache
def price(d,widths):
    n=2*d+1;assert len(widths)==n and all(a<=b for a,b in zip(widths,widths[1:]))
    # Exclude one of the fresh gamma pivot labels, so the two
    # possible old source zeros never enter the count.
    w=min(d-2,widths[-1]);M=tuple((i,min(w,v))for i,v in enumerate(widths)if v)[::-1]
    if not M or not w:return None
    V=[i for i in range(1,d)if i!=3]+[3]
    best=None
    # Align larger lower rays against the earlier λ names. Upper
    # matches then see a subset of the same descending widths.
    for r in range(1,min(d-1,len(M))+1):
      for anchor in (0,1,2):
        if anchor and len(M)<=r:continue
        rr=M[1:]if anchor==1 else M[:-1]if anchor==2 else M
        U0=M[0]if anchor==1 else M[-1]if anchor==2 else None
        ll=rr[:r];uu=rr[r:r+r];
        if not ll:continue
        up=[c for i,c in uu];low=[c for i,c in ll];
        assert all(a<=b for a,b in zip(up,low))
        fixed=2*(sum(up)+sum(low)+(U0[1]if U0 else 0))
        wing=sum(c-1 for i,c in enumerate(low,1)if i<=c)
        linear=[-x for x in low];valid=sum(i<=c for i,c in enumerate(low,1));coupled=0
        for j,c in enumerate(up,1):
            if j<=c:coupled+=min(c,valid,bisect_right(linear,-j))-1
        score=fixed+wing+coupled
        if best is None or score>best[0]:best=(score,r,anchor,ll,uu,U0,fixed,wing,coupled)
    if best is None:return None
    score,r,anchor,ll,uu,U0,fixed,wing,coupled=best
    plan={i:V[j]for j,(i,x)in enumerate(ll)};plan.update((i,d+V[j])for j,(i,x)in enumerate(uu));
    if U0:plan[U0[0]]=d
    Q=iter(i for i in range(n)if i not in plan.values());G=tuple(plan[i]if i in plan else next(Q)for i in range(n));
    left=iter([i for i in range(n-1)if i not in {d+j for j in V[:w]}]);H=tuple(next(left)for i in range(n-1-w))+tuple(d+j for j in V[:w][::-1]);
    return dict(rebate=score,base=fixed,edge4=wing,edge11=coupled,order_short=H,order_long=G,lambda_names=V[:w],lower_positions=[i for i,x in ll],upper_positions=[i for i,x in uu],anchor=-1 if U0 is None else U0[0])
