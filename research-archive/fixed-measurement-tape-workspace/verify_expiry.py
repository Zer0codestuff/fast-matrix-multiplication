#!/usr/bin/env python3
"""Exact small GF(2) replay of fixed-reread tape width; DP enumerates all flows."""
from itertools import product, permutations, combinations
from random import Random
import json

def xr(rows):
    a=0
    for x in rows: a^=x
    return a

def ranks(v):
    bas={}
    for x in v:
        while x:
            m=x.bit_length()-1
            if m in bas: x^=bas[m]
            else:
                bas[m]=x
                break
    return len(bas)

def sub(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x

def optimize(C,tape):
    n=len(C); m=sum(k=="w" for k,_ in tape); L=len(tape)
    writes={i:t for t,(k,i) in enumerate(tape,1) if k=="w"}
    positions=[tuple(t for t,(k,i) in enumerate(tape,1) if k=="r" and i==j)
               for j in range(n)]
    for j in range(n):
        for i in range(m):
            if (C[j]>>i)&1 and (not positions[j] or positions[j][0]>writes[i]):
                return None
    intervals=sorted(((pos, nxt, j) for j,pp in enumerate(positions)
                     for pos,nxt in zip(pp,(*pp[1:],L+1))),
                     key=lambda a:(-a[1],a[0],a[2]))
    future=[sum(1<<i for i in writes if writes[i]>t) for t in range(L+1)]
    active=[tuple(a for a,J in enumerate(intervals) if J[0]<=t<J[1])
            for t in range(L+1)]
    force={(a,t):sum(1<<i for i in writes if t<writes[i]<e)
           for a,(s,e,j) in enumerate(intervals) for t in range(s,e)}
    profiles=[]
    dims=0
    for a,(s,e,j) in enumerate(intervals):
        v=C[j]&force[a,s]; picked=False
        for t in range(s,e):
            P=force[a,t]; prev=tuple(k for k in active[t] if k<a)
            xx=[C[intervals[k][2]]&P for k in prev]
            full=[profiles[k]&future[t] for k in prev]
            hit=[u for u in range(1<<len(prev))
                 if xr(xx[l] for l in range(len(prev)) if (u>>l)&1)==C[j]&P]
            if hit:
                dims+=ranks(full)-ranks(xx)
                tail=sum(1<<i for i in writes if writes[i]>=e)
                v|=xr(profiles[k] for l,k in enumerate(prev)
                      if (hit[0]>>l)&1)&tail
                picked=True
                break
        if not picked: dims+=(future[s]^force[a,s]).bit_count()
        profiles.append(v)
    widths=[]
    last_width=0
    for t in range(L+1):
        aactive=active[t]
        w=0
        for i,a in enumerate(aactive):
            j=intervals[a][2]; P=force[a,t]
            xx=[C[intervals[b][2]]&P for b in aactive[:i]]
            w+=ranks([*xx,C[j]&P])>ranks(xx)
        widths.append(w)
        assert w==ranks([profiles[a]&future[t] for a in aactive])
        latest_r=ranks([C[intervals[a][2]]&force[a,t] for a in aactive])
        last_width=max(last_width,latest_r)
        if t<L and tape[t][0]=="w":
            i=tape[t][1]
            realized={intervals[a][2]:(profiles[a]>>i)&1 for a in aactive}
            assert all(realized.get(j,0)==(C[j]>>i)&1 for j in range(n))
    # Independent exhaustive enumeration of all sequential column-flow choices.
    # Peak width DP intentionally doesn't use the greedy rank increments.
    peak={(0,)*n:0}; exact={(0,)*n:1}
    for t,(k,i) in enumerate(tape,1):
        nw={}; ne={}
        nxt=next((q for q in positions[i] if q>t),L+1) if k=="r" else None
        force_read=sum(1<<r for r in writes if t<writes[r]<nxt) if nxt else 0
        for b,old in peak.items():
            if k=="r":
                opts=[]
                for u in sub(future[t]^force_read):
                    v=(C[i]&force_read)|u
                    opts.append((*b[:i],v,*b[i+1:]))
            else:
                if any((v>>i)&1!=(C[j]>>i)&1 for j,v in enumerate(b)):
                    continue
                opts=[tuple(v&future[t] for v in b)]
            for bb in opts:
                rt=ranks(bb)
                nw[bb]=min(nw.get(bb,10**9),max(old,rt))
                if rt==widths[t] and b in exact:
                    ne[bb]=ne.get(bb,0)+exact[b]
        assert nw
        peak,exact=nw,ne
    assert min(peak.values())==max(widths)
    assert sum(exact.values())==(1<<dims),(C,tape,widths,dims,exact)
    return (len(tape)+1,dims,last_width-max(widths))

def main():
    out={"feasible_tapes":0,"infeasible_tapes":0,"independent_exhaustive_dp_cut_counts":0,
         "latest_policy_strictly_worse":0,"max_latest_workspace_gap":0,
         "max_parameter_dimension_on_one_tape":0}
    inputs=[]
    rr=list(set(permutations((0,0,1,1))))
    ww=list(permutations((0,1)))
    for C,r,w,p in product(product(range(4),repeat=2),rr,ww,combinations(range(6),2)):
        a=iter(r); b=iter(w)
        tape=tuple(("w",next(b)) if i in p else ("r",next(a)) for i in range(6))
        inputs.append((C,tape))
    rng=Random(5662026)
    for _ in range(3000):
        C=tuple(rng.randrange(8) for _ in range(3))
        first=list(range(3)); rng.shuffle(first)
        rt=[("r",j) for j in first]
        rest=[("r",rng.randrange(3)) for _ in range(rng.randrange(2,7))]
        rest += [("w",i) for i in range(3)]
        rng.shuffle(rest)
        inputs.append((C,tuple(rt+rest)))
    for C,tape in inputs:
        ans=optimize(C,tape)
        if ans is None:
            out["infeasible_tapes"]+=1
        else:
            d,e,g=ans
            out["feasible_tapes"]+=1
            out["independent_exhaustive_dp_cut_counts"]+=d
            out["latest_policy_strictly_worse"]+=g>0
            out["max_latest_workspace_gap"]=max(out["max_latest_workspace_gap"],g)
            out["max_parameter_dimension_on_one_tape"]=max(out["max_parameter_dimension_on_one_tape"],e)
    print(json.dumps(out,indent=2))
if __name__=="__main__":
    main()
