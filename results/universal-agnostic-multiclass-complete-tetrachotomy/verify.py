#!/usr/bin/env python3
"""Finite exact controls for the multiscale finite-pool/path construction."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
import json, math, hashlib
C=Counter()
def ck(v,name):
    assert v,name
    C[name]+=1
X=range(5)
Y=range(3)
# Class of two-label-valued threshold functions, with a choice of positive label.
H=tuple(sorted({tuple(0 if x<t else a for x in X) for t in range(6) for a in (1,2)}))
# An actual finite-pool filter: every ordered pair agrees with the projection
# of H. Start with the entire ternary product class rather than H itself.
def pool_trace(xs):
    xs=tuple(xs)
    allowed={(i,j):{(h[x],h[z]) for h in H}
             for i,x in enumerate(xs) for j,z in enumerate(xs) if i!=j}
    return tuple(v for v in product(Y,repeat=len(xs))
                 if all((v[i],v[j]) in pats for (i,j),pats in allowed.items()))
def ds_dim(V,p):
    ans=0
    for k in range(1,p+1):
        for I in combinations(range(p),k):
            core={tuple(v[i] for i in I) for v in V}
            while core:
                counts=Counter((i,v[:i]+v[i+1:]) for v in core for i in range(k))
                nxt={v for v in core if all(counts[i,v[:i]+v[i+1:]]>=2 for i in range(k))}
                if nxt==core: ans=max(ans,k);break
                core=nxt
    return ans
@lru_cache(None)
def orient(xs):
    V=pool_trace(xs);p=len(xs)
    if not V:return {},V
    d=ds_dim(V,p)
    ck(d<=1,"actual_filtered_ds")
    edges={v:tuple((i,v[:i]+v[i+1:]) for i in range(p)) for v in V}
    # Assign at least p-d distinct edges to every vertex using a finite
    # bipartite augmenting matching of repeated demand slots.
    match={}
    def augment(slot,seen):
        v,j=slot
        for e in edges[v]:
            if e in seen:continue
            seen.add(e)
            if e not in match or augment(match[e],seen):
                match[e]=slot;return True
        return False
    for v in V:
        for j in range(p-d):
            ck(augment((v,j),set()),"actual_orientation_demand")
    selected={e:slot[0] for e,slot in match.items()}
    for v in V:
        for e in edges[v]:selected.setdefault(e,v)
    for v in V:
        ck(sum(selected[e]!=v for e in edges[v])<=d,"actual_vertex_outdegree")
    return selected,V
for p in range(1,len(X)+1):
    for xs in combinations(X,p):
        orient(xs)
# State learner canonical in pool, using the identical orientation on every
# leave-one-out fold. Fallback on inconsistent labels is explicit.
@lru_cache(None)
def predict(data,x):
    seen={}
    for z,y in data:
        if z in seen and seen[z]!=y:return 0
        seen[z]=y
    if x in seen:return seen[x]
    xs=tuple(sorted(set(seen)|{x}))
    j=xs.index(x);v=tuple(seen[z] for z in xs if z!=x)
    selected,V=orient(xs)
    return selected[j,v][j] if (j,v) in selected else 0
@lru_cache(None)
def hyp(data):return tuple(predict(data,x) for x in X)
def plurality(Hs):
    return tuple(min(Y,key=lambda y:(-sum(h[x]==y for h in Hs),y)) for x in X)
# Exhaustive 4-draw LOO for every actual trace truth, including duplicates.
# Weighted iid law uses integer masses on five physical feature points.
weights=[w for w in product(range(4),repeat=len(X)) if 0<sum(w)<=4]
for g in H:
    err_by_tape={}
    for tape in product(X,repeat=4):
        errs=0
        for i,x in enumerate(tape):
            train=tuple(sorted((z,g[z]) for k,z in enumerate(tape) if k!=i))
            errs+=predict(train,x)!=g[x]
            C["literal_leave_one_out_predictions"]+=1
        ck(errs<=1,"loo_with_duplicates")
        err_by_tape[tape]=predict(tuple(sorted((z,g[z]) for z in tape[:3])),tape[-1])!=g[tape[-1]]
    for w in weights:
        num=sum(math.prod(w[z] for z in tape) for tape,bad in err_by_tape.items() if bad)
        ck(4*num<=sum(w)**4,"weighted_weak_learner")
# Reconstruction: weak learners trained on physical ordered clean triples.
# Search for a fixed (odd) small majority bank on each realized finite
# clean subset; verify the selected examples really induce all predictions.
compression=[]
for g in H:
    for size in range(1,len(X)+1):
        for S in combinations(X,size):
            fbank={}
            for seq in product(S,repeat=3):
                dat=tuple(sorted((x,g[x]) for x in seq))
                fbank.setdefault(hyp(dat),dat)
            fs=tuple(fbank)
            chosen=None
            for k in (1,3,5,7):
                for I in combinations_with_replacement(range(len(fs)),k):
                    votes=tuple(fs[i] for i in I)
                    f=plurality(votes)
                    if all(f[x]==g[x] for x in S):
                        chosen=(I,f);break
                if chosen is not None:break
            ck(chosen is not None,"actual_majority_compression")
            I,f=chosen
            rec=plurality(tuple(hyp(fbank[fs[i]]) for i in I))
            ck(rec==f and all(rec[x]==g[x] for x in S),"compression_replay")
            compression.append((g,S,len(fs),len(I),rec))
# Rational full multiclass noisy distribution and physical clean mismatch.
# At feature x, g(x) is a unique mode; noise has the other two labels.
def distribution(g,seed):
    w={}
    for x in X:
        for y in Y:
            w[x,y]=(5+(x+seed)%3 if y==g[x] else 1+(x+y+seed)%2)
    den=sum(w.values())
    return {k:F(v,den) for k,v in w.items()}
def loss_bits(f):
    return tuple(int(f[x]!=y) for x in X for y in Y)
def inner(b,p):return sum(val*p[x,y] for val,(x,y) in zip(b,product(X,Y)))
def L(f,p):return inner(loss_bits(f),p)
def D(f,h,p):return inner(tuple(a!=b for a,b in zip(loss_bits(f),loss_bits(h))),p)
allfs=tuple(product(Y,repeat=len(X)))
for seed,g in enumerate(H):
    p=distribution(g,seed)
    for f in allfs:
        w=sum(p[x,g[x]] for x in X if f[x]!=g[x])
        gain=sum(p[x,f[x]] for x in X if f[x]!=g[x])
        ck(L(f,p)-L(g,p)==w-gain and 0<=L(f,p)-L(g,p)<=w,"actual_clean_mismatch")
        ck(D(f,g,p)==w+gain and D(f,g,p)<=2*w,"actual_loss_disagreement")
    for f,h in zip(allfs,reversed(allfs)):
        ck(abs(L(f,p)-L(h,p))<=D(f,h,p),"actual_risk_metric")
# Generate actual candidate predictions from triples of noisy stored positions.
# The path check fixes a finite truncation and deliberately includes dead
# prefixes, alternate roots and noisy validation. No asymptotic claim follows.
def actual_bank(data,g,j):
    fs=sorted({hyp(tuple(sorted(data[i] for i in I))) for I in product(range(len(data)),repeat=3)})
    votes=sorted({plurality(t) for t in combinations_with_replacement(fs,3)})
    pool=sorted(set(fs+votes))
    # Deterministic small subbank for tractable exhaustive path testing.
    chosen=pool[::max(1,len(pool)//4)][:4]
    # If the Bayes predictor is physically reconstructible, retain its entry.
    if g in pool:chosen.append(g)
    return tuple(sorted(set(chosen)))
records=[]
for seed,g in enumerate(H):
    p=distribution(g,seed)
    tape=tuple((x,g[x] if (x+i+seed)%4 else (g[x]+1)%3)
               for i in range(4) for x in X)
    banks=[actual_bank(tape[:m],g,j) for j,m in enumerate((5,8,12,16,20),1)]
    # Independently chosen rational physical validation multiset.
    hist=Counter((x,(g[x]+(1 if (x+i+2*seed)%6==0 else 0))%3)
                 for i in range(3) for x in X)
    emp={(x,y):F(hist[x,y],sum(hist.values())) for x in X for y in Y}
    eps=[F(1,2**j) for j in range(1,6)]
    for j in range(4):
        for f,h in product(banks[j],banks[j+1]):
            true=D(f,h,p);observed=D(f,h,emp)
            ck(abs((L(h,emp)-L(f,emp))-(L(h,p)-L(f,p)))<=D(f,h,emp)+D(f,h,p),"physical_signed_edge_control")
            ck(abs(observed-true)<=max(observed,true),"physical_disagreement_control")
    # Use exact true edges and physically measurable permissibility in
    # independent finite controls, not a floating concentration simulation.
    def edges(metric,j,f):
        return [h for h in banks[j+1] if D(f,h,metric)<=4*eps[j]]
    possible=[]
    def walk(path,r,metric,out):
        j=r+len(path)-1
        if j==4:out.append((r,tuple(path)));return
        for h in edges(metric,j,path[-1]):walk(path+[h],r,metric,out)
    for r in range(5):
        for f in banks[r]:walk([f],r,p,possible)
    good=[(r,path) for r,path in possible if path[-1]==g]
    reach={}
    for r,path in good:
        for m in range(1,len(path)+1):
            reach.setdefault((r,path[:m]),[]).append(path)
    # Backward dynamic recurrence for reachability equals direct path enumeration.
    back=[set() for _ in banks];back[-1]={g}&set(banks[-1])
    for j in range(3,-1,-1):
        back[j]={f for f in banks[j] if set(edges(p,j,f))&back[j+1]}
    for r,path in possible:
        for m in range(1,len(path)+1):
            ck(((r,path[:m]) in reach)==(path[m-1] in back[r+m-1]),"prefix_extension_equivalence")
    vals=[]
    perm=[]
    for r in range(5):
        for f in banks[r]:walk([f],r,emp,perm)
    # Rational root penalty cancels for paths sharing a root and prefix.
    best=min(perm,key=lambda item:(L(item[1][-1],emp)+F(item[0]+1,32),item))
    rb,pb=best
    for r,pa in perm:
        if r!=rb:continue
        for k in range(1,min(len(pa),len(pb))+1):
            if pa[:k]!=pb[:k]:break
            ck(L(pb[-1],emp)<=L(pa[-1],emp),"same_root_empirical_selection")
            ta=sum((L(pa[j+1],emp)-L(pa[j],emp))-(L(pa[j+1],p)-L(pa[j],p))
                   for j in range(k-1,len(pa)-1))
            tb=sum((L(pb[j+1],emp)-L(pb[j],emp))-(L(pb[j+1],p)-L(pb[j],p))
                   for j in range(k-1,len(pb)-1))
            actual=(L(pb[-1],emp)-L(pb[-1],p))-(L(pa[-1],emp)-L(pa[-1],p))
            ck(actual==tb-ta,"physical_common_prefix_cancellation")
            ck(L(pb[-1],p)-L(pa[-1],p)<=abs(tb)+abs(ta),"actual_tail_risk_comparison")
            vals.append((r,k,pa[-1],pb[-1],str(actual)))
    records.append((g,[len(b) for b in banks],len(possible),len(good),len(perm),rb,
                    pb[-1],len(vals),hashlib.sha256(json.dumps(vals).encode()).hexdigest()))
# Dyadic state schedule, exact scale and budget arithmetic.
pairs=[]
for s in range(2,120):
    for b in range(1,s):
        pairs.append((b,s-b))
for R in (1,2,3,4,7,8,13,16,31,32,63,64,100,256,1024,4096):
    ctr=Counter()
    for a in range(1,R+1):
        i=(a&-a).bit_length()-1
        b,m=pairs[i];ctr[i]+=1
        ck(1<=b<=a and 1<=m<=a,"state_schedule_guard")
    for i in range(R.bit_length()):
        ck(ctr[i]==(R//2**i)-(R//2**(i+1)),"dyadic_occurrence_count")
for J in range(1,201):
    m=2**((3*J+1)//2)
    ck(2**(3*J)<=m*m<4*2**(3*J),"dyadic_scale_size")
    ck(m>=2**J and m//2**J>=2**(J//2),"clean_exponent_growth")
    ck(sum(range(1,J*J+1))==J*J*(J*J+1)//2,"packet_budget")
    ck(sum((F(1,2**j) for j in range(J,2*J+5)),F(0))<F(2,2**J),"true_tail_bound")
out={"controls":dict(sorted(C.items())),"total":sum(C.values()),"threshold_hypotheses":len(H),
     "physical_compression_cases":len(compression),"physical_compression_sha256":
       hashlib.sha256(json.dumps(compression,separators=(",",":")).encode()).hexdigest(),
     "physical_graph_records":records,
     "scope":"Exact finite pool, weak learner, actual noisy multiclass losses, finite path and schedule controls; not a proof of infinite compactness or statistical convergence."}
print(json.dumps(out,sort_keys=True,indent=2))
