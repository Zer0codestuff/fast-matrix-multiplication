from fractions import Fraction as F
import itertools as I
import json
import random

rng=random.Random(236528)
checks={}
def ck(key,x):
    assert x,key
    checks[key]=checks.get(key,0)+1
def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),F(0))
def mm(a,b):
    return [[dot(row,col) for col in zip(*b)] for row in a]
def mv(a,x):
    return [dot(row,x) for row in a]
def tr(a): return list(map(list,zip(*a)))
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def ind(n,s): return [F(i in s) for i in range(n)]
def subsets(n,k): return list(I.combinations(range(n),k))
def inner(a,b): return dot(a,b)/len(a)
def projector(n,r):
    # A literal rational Householder bank times a coordinate projector.
    w=[F(rng.randrange(-3,4)) for i in range(n)]
    if not any(w): w[0]=1
    d=dot(w,w)
    h=[[F(i==j)-2*w[i]*w[j]/d for j in range(n)] for i in range(n)]
    q=mm([row[:r] for row in h],tr([row[:r] for row in h]))
    ck("actual_rational_projector",mm(q,q)==q and tr(q)==q)
    ck("actual_projector_trace",sum(q[i][i] for i in range(n))==r and all(0<=q[i][i]<=1 for i in range(n)))
    return q

# Graphs specified by integer symmetric slot multiplicities.  Each row
# has the same number of slots. Keep parallel labels, including loops.
graphs=[]
for n in (3,4,5,6):
    for steps in ((0,1,-1),(0,0,1,-1),(1,-1,2,-2)):
        a=[[0]*n for _ in range(n)]
        for i in range(n):
            for d in steps: a[i][(i+d)%n]+=1
        graphs.append(a)
# disconnected, genuinely noncirculant degree-regular multigraph
graphs.append([[2,1,1,0,0,0],
               [1,1,2,0,0,0],
               [1,2,1,0,0,0],
               [0,0,0,0,2,2],
               [0,0,0,2,1,1],
               [0,0,0,2,1,1]])
for a in graphs:
    n=len(a); d=sum(a[0])
    ck("symmetric_slot_graph",tr(a)==a and all(sum(row)==d for row in a))
    P=[[F(x,d) for x in row] for row in a]
    # Exercise exact rational off-diagonal floor and loop correction on an
    # actual differently weighted transition bank.
    for den in (7,19,43):
        R=[[F(int(den*P[i][j]),den) if i!=j else F(0)
            for j in range(n)] for i in range(n)]
        for i in range(n): R[i][i]=1-sum(R[i])
        ck("physical_rounding_stochastic",tr(R)==R and all(sum(row)==1 and min(row)>=0 for row in R))
        for k in range(1,n//2+1):
            for S in subsets(n,k):
                p=F(sum(P[i][j] for i in S for j in range(n) if j not in S),k)
                q=F(sum(R[i][j] for i in S for j in range(n) if j not in S),k)
                ck("actual_exit_rounding",0<=p-q<=F(n,den))
    for k in range(2,n//2+1):
        ss=subsets(n,k); svec=[ind(n,s) for s in ss]; delta=F(k,n)
        eta=max(inner(s,mv(P,s))/delta for s in svec)
        powers=[P]
        for lag in range(2,5): powers.append(mm(powers[-1],P))
        for s,S in zip(svec,ss):
            p=mv(P,s); T=sorted(range(n),key=lambda j:-p[j])[:k]
            ck("actual_top_k_mass",sum(p[v] for v in T)/n<=6*eta*delta)
            ck("actual_outside_entry",all(p[v]<=6*eta for v in range(n) if v not in T))
            ck("actual_P_squared_mass",inner(p,p)<=12*eta*delta)
            for t,Tup in zip(svec,ss):
                cross=inner(s,mv(P,t))
                ck("actual_cross_one",cross<=6*eta*delta)
                B=tuple(sorted(set(S)|set(Tup)))
                if k>=2:
                    bank=[ind(n,C) for C in I.combinations(B,k)]
                    whole=ind(n,B)
                    av=sum(inner(C,mv(P,C)) for C in bank)/len(bank)
                    ck("exact_k_subsample_union",inner(whole,mv(P,whole))/6<=av<=eta*delta)
                for lag,PP in enumerate(powers[1:],2):
                    x=inner(s,mv(PP,t))
                    ck("actual_lag_cross",x<=12*eta*delta)
                    PP0=eye(n) if lag==2 else powers[lag-3]
                    ck("literal_lag_pullback",x==inner(mv(P,s),mv(PP0,mv(P,t))))
    # Literal walk-tag banks. Each (initial vertex, sequence of slots) is unique.
    succ=[list(j for j in range(n) for _ in range(a[i][j])) for i in range(n)]
    for ell in (2,3,4):
        paths=[]
        for i in range(n):
            for choices in I.product(range(d),repeat=ell-1):
                w=[i]
                for c in choices: w.append(succ[w[-1]][c])
                paths.append(tuple(w))
        W=len(paths)
        ck("actual_labelled_walk_count",W==n*d**(ell-1))
        # Actual sparse tensor with one coordinate per path+tag.
        cells={w+(tag,):1 for tag,w in enumerate(paths)}
        ck("literal_binary_tensor_norm",len(cells)==W and sum(v*v for v in cells.values())==W)
        # Compare actual flattened row Gram, not merely row masses.
        for mode in range(ell):
            rows=[{} for _ in range(n)]
            for idx,val in cells.items():
                rows[idx[mode]][idx[:mode]+idx[mode+1:]]=val
            for i,j in I.product(range(n),repeat=2):
                g=sum(v*rows[j].get(idx,0) for idx,v in rows[i].items())
                ck("actual_leaf_gram",g==int(i==j)*d**(ell-1))
        for k in range(2,n//2+1):
            ss=subsets(n,k); delta=F(k,n)
            eta=max(inner(ind(n,S),mv(P,ind(n,S)))/delta for S in ss)
            masks=[]
            for mode in range(ell):
                m={}
                for S in ss:
                    mask=sum(1<<j for j,w in enumerate(paths) if w[mode] in S)
                    m[S]=mask
                    ck("actual_single_hit",mask.bit_count()*n==W*k)
                masks.append(m)
            for S in ss:
                mask=0
                for m in masks: mask|=m[S]
                hits=F(mask.bit_count(),W)
                ssphi=1-inner(ind(n,S),mv(P,ind(n,S)))/delta
                ck("actual_same_set_first_entry",hits<=delta*(1+(ell-1)*ssphi))
            best=W
            for profile in I.product(ss,repeat=ell):
                ev=[m[S] for m,S in zip(masks,profile)]
                mask=0
                for x in ev: mask|=x
                union=mask.bit_count(); best=min(best,union)
                pair=sum((ev[i]&ev[j]).bit_count() for i in range(ell) for j in range(i))
                ck("literal_Bonferroni",union>=ell*k*W//n-pair)
                ck("all_profiles_sound",F(union,W)>=ell*delta*(1-6*(ell-1)*eta))
            ck("all_profiles_nonzero_opt",F(best,W)>=delta)
            qs=[projector(n,n-k) for _ in range(ell)]
            diag=[[q[i][i] for i in range(n)] for q in qs]
            # Physical projected tag slices; each entry is product of
            # actual column entries in the projected walk tensor.
            for tag in sorted(set([0,W//2,W-1,rng.randrange(W)])):
                w=paths[tag]
                slice_norm=F(0)
                for out in I.product(range(n),repeat=ell):
                    v=F(1)
                    for i in range(ell): v*=qs[i][out[i]][w[i]]
                    slice_norm+=v*v
                expected=F(1)
                for i in range(ell): expected*=diag[i][w[i]]
                ck("actual_noncoordinate_tensor_slice",slice_norm==expected)
            def capture(ds):
                out=F(0)
                for w in paths:
                    x=F(1)
                    for i in range(ell): x*=ds[i][w[i]]
                    out+=x
                return out
            orig=capture(diag)
            # Exact hypersimplex sequential best responses.
            for mode in range(ell):
                c=[F(0)]*n
                for w in paths:
                    x=F(1)
                    for i in range(ell):
                        if i!=mode: x*=diag[i][w[i]]
                    c[w[mode]]+=x
                take=sorted(range(n),key=lambda j:-c[j])[:n-k]
                prev=capture(diag)
                diag[mode]=ind(n,take)
                ck("actual_linear_vertex_round",capture(diag)>=prev)
            new=capture(diag)
            ck("actual_full_rounding_loss",orig<=new<=W-best)
            # Actual coordinate tensor norm from tags and rounded positions.
            keep=sum(1 for w in paths if all(diag[i][w[i]] for i in range(ell)))
            ck("actual_coordinate_opt_identity",new==keep and W-keep>=best)

# Dense high-expansion independent walk with R=J/N, where the actual
# union probabilities and lag products have closed-form exact values.
for N in (16,64,256,1024,4096):
    for k in (1,2,3):
        delta=F(k,N); eta=delta
        for ell in (2,3,5,9):
            u=1-(1-delta)**ell
            ck("independent_walk_exact_union",u>=ell*delta*(1-6*(ell-1)*eta))
            ck("independent_walk_pair_probability",delta*delta<=12*eta*delta)

for ell in range(2,41):
    for gamma in (F(1,100),F(1,5),F(1,2),F(ell-1,2)):
        eta=gamma/(16*ell*ell)
        G=ell*(1-6*(ell-1)*eta)/(1+(ell-1)*eta)
        ck("rational_SSE_gap",G>ell-gamma/2)
        t=gamma/(100*ell)
        ck("strict_positive_perturbation_gap",G*((1-t)/(1+t))**2>ell-gamma)
        for N,W in ((3,7),(8,73),(41,1024)):
            L=N**ell*W
            M=(100*ell*L/gamma).__ceil__()
            ck("positive_integer_scale_guard",F(L,M*M)<=t*t)
print(json.dumps({"checks":checks,"total":sum(checks.values())},sort_keys=True,indent=2))
