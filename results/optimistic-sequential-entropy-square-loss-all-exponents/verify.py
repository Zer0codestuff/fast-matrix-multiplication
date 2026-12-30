#!/usr/bin/env python3
"""Literal finite controls for the accompanying abstract square-loss proof."""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt
from collections import Counter
import json
import random

rng=random.Random(30122026)
count=Counter()
stats=Counter()

def check(x,k):
    assert x,k
    count[k]+=1

def bits_paths(t):
    for eps in product((-1,1),repeat=t):
        u=0; row=[]
        for e in eps:
            row.append(u); u=2*u+(1 if e<0 else 2)
        yield eps,tuple(row)

def clip(a,b):
    return min(b,max(-b,a))

def shrink(a,b):
    return (1 if a>=0 else -1)*max(Q(0),abs(a)-b)

def ceil_log2(n):
    assert n>=1
    return (n-1).bit_length()

def ceil_sqrt_q(q,den=64):
    if not q: return Q(0)
    # exact ceiling of sqrt(q)*den
    z=(q.numerator*den*den + q.denominator-1)//q.denominator
    a=isqrt(z)
    if a*a<z: a+=1
    v=Q(a,den)
    check(v*v>=q,"sqrt_upper")
    return v

def quantize(x,delta):
    return ((x+delta/2)//delta)*delta

def average(x):
    return sum(x,Q(0))/len(x)

# Actual predictable binary trees, all functions restricted to the same context
# tree (node labels unique). Covers deliberately include path-only approximants
# which can be wildly wrong elsewhere. Make fixed banks first, THEN take all
# sign paths. In particular every difference tree is globally clipped.
for trial in range(36):
    t=2+trial%3
    P=list(bits_paths(t))
    d=2**t-1
    nf=2+trial%4
    mu=tuple(Q(rng.randrange(-4,5),4) for _ in range(d))
    eta=tuple(Q(rng.randrange(-4,5),4) for _ in range(d))
    fs=[tuple(Q(rng.randrange(-8,9),8) for _ in range(d)) for _ in range(nf)]
    G=[tuple(a-b for a,b in zip(f,mu)) for f in fs]
    gamma=Q(1,2+trial%3)
    J=1+trial%3
    delta=[gamma/(2**j) for j in range(J+1)]
    V=[]; selected=[]
    for j,delt in enumerate(delta):
        bank=set(); sel={}
        # Path-specific banks need only approximate a designated actual path.
        for fi,g in enumerate(G):
            for pi,(_,path) in enumerate(P):
                s=set(path)
                if trial%3==0:
                    v=tuple(quantize(a,delt) for a in g)
                else:
                    v=tuple(quantize(a,delt) if u in s else Q(rng.randrange(-16,17),4)
                            for u,a in enumerate(g))
                for u in path: check(abs(v[u]-g[u])<=delt,"actual_cover")
                bank.add(v)
                sel[fi,pi]=v
        V.append(sorted(bank))
        selected.append(sel)
    N=[len(bank) for bank in V]
    V0=sorted(set(tuple(shrink(a,gamma) for a in v) for v in V[0]))
    b=[None]+[3*delta[j-1] for j in range(1,J+1)]
    W=[]
    for j in range(1,J+1):
        parentbank=V0 if j==1 else V[j-1]
        bank=sorted(set(tuple(clip(a-c,b[j]) for a,c in zip(v,w))
                        for v in V[j] for w in parentbank))
        check(len(bank)<=N[j]*N[j-1],"bank_cardinality")
        W.append(set(bank))
    H=[ceil_log2(x) for x in N] # natural log upper, since ln2<1.
    C=[8*b[j]**2*(H[j]+H[j-1]) for j in range(1,J+1)]
    C.append(4*t*delta[J]**2)
    roots=[ceil_sqrt_q(q)+Q(1,64) for q in C]
    alpha=Q(1+trial%7,8)
    penalty=[alpha*a/sum(roots) for a in roots]
    check(sum(penalty)==alpha and min(penalty)>0,"allocation")
    ledger=sum(c/a for c,a in zip(C,penalty))
    check(ledger <= sum(roots)**2/alpha,"allocation_budget")
    coarse_values=[]; differences=[[] for _ in W]; exact_values=[]
    for pi,(eps,path) in enumerate(P):
        e2=sum(eta[u]**2 for u in path)
        def lin(v):
            return sum(4*e*eta[u]*v[u] for e,u in zip(eps,path))
        coarse=max(lin(v)-sum(v[u]**2 for u in path) for v in V0)
        coarse_values.append(coarse)
        fine=[max(lin(w)-penalty[j]*e2 for w in bank)
              for j,bank in enumerate(W)]
        for j,value in enumerate(fine): differences[j].append(value)
        target=[]
        for fi,g in enumerate(G):
            v=[selected[j][fi,pi] for j in range(J+1)]
            sv=tuple(shrink(a,gamma) for a in v[0])
            clipped=[]
            for j in range(1,J+1):
                prev=sv if j==1 else v[j-1]
                clipped.append(tuple(clip(a-c,b[j]) for a,c in zip(v[j],prev)))
                for u in path:
                    check(abs(v[j][u]-prev[u])<=b[j],"selected_no_clipping")
                check(clipped[-1] in W[j-1],"actual_bank_membership")
            resid=tuple(a-c for a,c in zip(g,v[-1]))
            for u in path:
                check(abs(sv[u])<=abs(g[u]),"one_sided_shrink")
                check(abs(g[u]-sv[u])<=2*gamma,"coarse_distance")
                check(sv[u]==0 or sv[u]*g[u]>=0,"shrink_sign")
                check(sv[u]+sum(w[u] for w in clipped)+resid[u]==g[u],"literal_telescoping")
            res=lin(resid)-penalty[-1]*e2
            check(res<=C[-1]/penalty[-1],"pathwise_residual")
            check(lin(resid)**2 <= 16*delta[J]**2*t*e2,"literal_residual_cauchy")
            val=lin(g)-sum(g[u]**2 for u in path)-alpha*e2
            decomp=(lin(sv)-sum(sv[u]**2 for u in path)
                    +sum(lin(w)-penalty[j]*e2 for j,w in enumerate(clipped))+res)
            check(val<=decomp,"one_sided_offset")
            check(decomp<=coarse+sum(fine)+res,"finite_bank_dominance")
            target.append(val)
        exact_values.append(max(target))
    check(average(coarse_values)<=8*H[0],"actual_coarse_bound")
    for j,vals in enumerate(differences):
        check(average(vals)<=C[j]/penalty[j],"actual_fine_bound")
    check(average(exact_values)<=8*H[0]+ledger,"literal_master_bound")
    stats["tree_games"]+=1
    stats["actual_paths"]+=len(P)
    stats["actual_cover_trees"]+=sum(N)
    stats["actual_difference_trees"]+=sum(len(w) for w in W)

# Literal sharp distinct-coordinate lower. The examples below choose rational
# amplitudes at dyadic ranks rather than evaluate irrational exponents.
for n in range(1,33):
    for aj in range(1,9):
        A=tuple(Q(aj,32+(i%7)) for i in range(n))
        for bj in range(9):
            b=Q(bj,16)
            for a in A:
                check(a+b<=1,"bounded_labels")
                for pred in (Q(-1),Q(-1,4),Q(0),Q(1,3),Q(1)):
                    avg=((pred-a-b)**2+(pred+a+b)**2)/2
                    check(avg-b*b==pred*pred+a*a+2*a*b,"distinct_literal_loss")
                    check(avg-b*b>=a*a+2*a*b,"distinct_gain")
            loss=n*b*b
            gain=sum(a*a+2*a*b for a in A)
            check(gain>=n*min(A)**2+2*n*b*min(A),"distinct_total")
            check(loss<=n,"distinct_budget")
            stats["distinct_models"]+=1

# Exact binomial random walk moments and literal best sign comparator.
for r in list(range(1,129))+list(range(137,513,11)):
    den=2**r
    p=[(2*j-r,comb(r,j)) for j in range(r+1)]
    check(sum(w for s,w in p)==den,"binomial_mass")
    M=lambda k: Q(sum(abs(s)**k*w for s,w in p),den)
    m1,m2,m4=M(1),M(2),M(4)
    check(m2==r and m4==3*r*r-2*r,"binomial_moments")
    check(m1*m1*m4>=m2**3,"literal_holder")
    check(3*m1*m1>=r,"sign_moment_bound")
    for h in range(1,9):
        a=Q(h,32*(isqrt(r)+1))
        check(3*a*a*r<=1,"small_amplitude")
        for s,w in p:
            costplus=r+r*a*a-2*a*s
            costminus=r+r*a*a+2*a*s
            check(min(costplus,costminus)==r+r*a*a-2*a*abs(s),"actual_best_sign")
            check(0<=min(costplus,costminus)<=4*r,"actual_block_budget")
        gain=2*a*m1-r*a*a
        check(gain>=0 and 3*gain*gain>=a*a*r,"actual_block_gain")
        stats["repeated_models"]+=1

# Literal hierarchical comparator: each actual random-label tape on n=4 and
# n=16, all chosen prefix levels, all leaf costs. Verify its linear expansion
# via subtree sums and the uniform quadratic bound.
for m in (1,2):
    n=4**m
    j0=max(1,(m+1)//2)
    c=Q(1,4)
    for signs in product((-1,1),repeat=n):
        vals=[Q(0)]*n
        linear=Q(0)
        for j in range(j0,m+1):
            width=4**(m-j)
            v=c/(2**j)
            for lo in range(0,n,width):
                s=sum(signs[lo:lo+width]); orient=(s>0)-(s<0)
                linear+=v*abs(s)
                for i in range(lo,lo+width):
                    vals[i]+=v*orient
        quad=sum(x*x for x in vals)
        check(linear==sum(a*b for a,b in zip(vals,signs)),"hierarchical_linear")
        check(quad<=4*c*c*(2**m),"hierarchical_penalty")
        check(sum((a-b)**2 for a,b in zip(vals,signs))==n+quad-2*linear,
              "hierarchical_literal_loss")
        stats["hierarchical_tapes"]+=1

# Epoch accounting: all possible numbers of started epochs, various losses,
# and explicit rational exponents 1/2 or 1/3 via Q_j growth factors 4 or 8.
for U in (4,8,16,64):
    for g in (4,8):
        for J in range(12):
            q=[U*g**j for j in range(J+1)]
            for j in range(J+1):
                check(q[j]>=U,"epoch_threshold")
            for rem in (0,1,q[J]//2,q[J],q[J]+4):
                cum=sum(q[:-1])+rem
                check(q[J]<=g*(cum+U),"epoch_activated_threshold")
            # Sum geometric weights proportional to Q_j^r/(1+r);
            # both chosen cases have weights <= 2^j and exactly that
            # growth for r=1,g=4 and r=1/2,g=8.
            check(sum(2**j for j in range(J+1))<2*2**J,"epoch_geometric")
            stats["epoch_ledgers"]+=1


# Critical shared-bank controls. Actual small predictable trees exercise many
# eta bands by using J corresponding to a padded virtual horizon 4**J. Each
# scale cover is fixed independently of the sign-path selection. Off-path
# entries are arbitrary, forcing the nodewise clipping and masking.
for trial in range(24):
    t=3
    P=list(bits_paths(t))
    d=2**t-1
    J=2+trial%4
    alpha=Q(1+trial%5,8)
    m=1
    while Q(8,2**m)>alpha/2: m+=1
    last=J-1+m
    delta=[Q(1,2**j) for j in range(last+1)]
    vals=[Q(0),delta[J]/2,delta[J]] + [
        a*delta[j]*Q(z,4) for j in range(J)
        for a in (-1,1) for z in (3,4)]
    eta=tuple(vals[rng.randrange(len(vals))] for _ in range(d))
    band=[]
    for z in eta:
        if abs(z)<=delta[J]:
            band.append(-1)
        else:
            matches=[j for j in range(J) if delta[j+1]<abs(z)<=delta[j]]
            check(len(matches)==1,"critical_unique_band")
            band.append(matches[0])
    active=lambda k,u: 0<=band[u]<k<=band[u]+m
    for u,j in enumerate(band):
        check(sum(active(k,u) for k in range(1,last+1))==(m if j>=0 else 0),
              "critical_exact_active_count")
    G=[tuple(Q(rng.randrange(-16,17),8) for _ in range(d)) for _ in range(2+trial%2)]
    V=[]; Sel=[]
    for k in range(last+1):
        bank=set(); sel={}
        for fi,g in enumerate(G):
            for pi,(_,path) in enumerate(P):
                chosen=set(path)
                v=tuple(quantize(a,delta[k]) if u in chosen else Q(rng.randrange(-16,17),4)
                        for u,a in enumerate(g))
                for u in path:
                    check(abs(v[u]-g[u])<=delta[k],"critical_actual_cover")
                bank.add(v); sel[fi,pi]=v
        V.append(bank); Sel.append(sel)
    N=[len(bank) for bank in V]
    H=[ceil_log2(n) for n in N]
    Coarse=[set(tuple(shrink(v[u],delta[j]) if band[u]==j else Q(0)
                    for u in range(d)) for v in V[j]) for j in range(J)]
    B=[None]+[3*delta[k-1] for k in range(1,last+1)]
    def mkfine(k,v,w):
        return tuple(clip(v[u]-(shrink(w[u],delta[k-1]) if band[u]==k-1 else w[u]),B[k])
                     if active(k,u) else Q(0) for u in range(d))
    W=[None]+[set(mkfine(k,v,w) for v in V[k] for w in V[k-1])
              for k in range(1,last+1)]
    for k in range(1,last+1):
        check(len(W[k])<=N[k]*N[k-1],"critical_shared_bank_size")
    a=alpha/(2*m)
    coarse_values=[[] for _ in range(J)]
    fine_values=[[] for _ in range(last+1)]
    exact_values=[]
    for pi,(eps,path) in enumerate(P):
        def lin(v): return sum(4*e*eta[u]*v[u] for e,u in zip(eps,path))
        small=4*sum(eta[u]**2 for u in path if band[u]<0)
        check(small<=4,"critical_small_node_budget")
        cm=[max(lin(v)-sum(v[u]**2 for u in path) for v in bank) for bank in Coarse]
        for j,z in enumerate(cm): coarse_values[j].append(z)
        penalties=[a*sum(eta[u]**2 for u in path if active(k,u))
                   for k in range(1,last+1)]
        fm=[max(lin(v)-penalties[k-1] for v in W[k]) for k in range(1,last+1)]
        for k,z in enumerate(fm,1): fine_values[k].append(z)
        check(sum(penalties)==alpha/2*sum(eta[u]**2 for u in path if band[u]>=0),
              "critical_literal_noise_allocation")
        target=[]
        for fi,g in enumerate(G):
            v=[Sel[k][fi,pi] for k in range(last+1)]
            cv=[tuple(shrink(v[j][u],delta[j]) if band[u]==j else Q(0)
                      for u in range(d)) for j in range(J)]
            fw=[None]+[mkfine(k,v[k],v[k-1]) for k in range(1,last+1)]
            for j in range(J):
                check(cv[j] in Coarse[j],"critical_literal_coarse_member")
            for k in range(1,last+1):
                check(fw[k] in W[k],"critical_literal_fine_member")
            for u,e in zip(path,eps):
                j=band[u]
                value=4*e*eta[u]*g[u]-g[u]**2-alpha*eta[u]**2
                if j<0:
                    check(value<=4*eta[u]**2,"critical_small_square_completion")
                else:
                    check(abs(cv[j][u])<=abs(g[u]),"critical_shrink")
                    for k in range(j+1,j+m+1):
                        raw=v[k][u]-(shrink(v[k-1][u],delta[k-1]) if k==j+1 else v[k-1][u])
                        check(fw[k][u]==raw,"critical_actual_no_clipping")
                    res=g[u]-v[j+m][u]
                    check(cv[j][u]+sum(fw[k][u] for k in range(1,last+1))+res==g[u],
                          "critical_telescoping")
                    check(abs(4*eta[u]*res)<=alpha*eta[u]**2/2,
                          "critical_half_noise_residual")
                    decomp=(4*e*eta[u]*cv[j][u]-cv[j][u]**2+
                            sum(4*e*eta[u]*fw[k][u]-a*eta[u]**2
                                for k in range(j+1,j+m+1)))
                    check(value<=decomp,"critical_node_domination")
            y=lin(g)-sum(g[u]**2+alpha*eta[u]**2 for u in path)
            check(y<=small+sum(cm)+sum(fm),"critical_actual_bank_domination")
            target.append(y)
        exact_values.append(max(target))
    for j in range(J):
        check(average(coarse_values[j])<=8*delta[j]**2*H[j],"critical_coarse_mgf_control")
    for k in range(1,last+1):
        check(average(fine_values[k])<=8*B[k]**2*(H[k]+H[k-1])/a,
              "critical_fine_mgf_control")
    upper=4+sum(8*delta[j]**2*H[j] for j in range(J))+sum(
        8*B[k]**2*(H[k]+H[k-1])/a for k in range(1,last+1))
    check(average(exact_values)<=upper,"critical_actual_master")
    stats["critical_tree_games"]+=1
    stats["critical_actual_shared_trees"]+=sum(len(W[k]) for k in range(1,last+1))

# Actual interval-pattern census: zero means empty, one starts a new interval
# (possibly directly after another), two continues the last active interval.
for J0 in range(1,11):
    patterns=0
    for state in product((0,1,2),repeat=J0):
        intervals=[]
        valid=True
        for r,z in enumerate(state):
            if z==1: intervals.append([r,r])
            elif z==2:
                if not intervals or intervals[-1][1]!=r-1:
                    valid=False; break
                intervals[-1][1]=r
        if not valid: continue
        patterns+=1
        counts=[0]*J0
        for st,en in intervals:
            for r in range(st,en+1):
                counts[r]+=4**st*4**(r-st)
        for r in range(J0):
            check(counts[r]==(0 if state[r]==0 else 4**r),"critical_actual_sign_slots")
        check(sum(counts)<=sum(4**r for r in range(J0)),"critical_entropy_census")
    check(patterns<=3**J0,"critical_pattern_census")
    stats["critical_interval_patterns"]+=patterns

# Literal forest physical leaf loss on several different roots/levels and
# exact binomial average at each level, with distinct scales simultaneously.
c=Q(1,16)
for s0 in range(4):
    for h in range(1,4):
        en=s0+h-1
        N=4**en
        if N>1024: continue
        for b in (Q(1,4),Q(1,2),Q(1)):
            for tr in range(8):
                signs=[rng.choice((-1,1)) for _ in range(N)]
                f=[Q(0)]*N
                linear=Q(0)
                for r in range(s0,en+1):
                    width=N//4**r
                    alev=c/(2**r)
                    for lo in range(0,N,width):
                        sub=sum(signs[lo:lo+width])
                        sg=(sub>0)-(sub<0)
                        linear+=b*alev*abs(sub)
                        for i in range(lo,lo+width): f[i]+=alev*sg
                quad=sum(x*x for x in f)
                check(linear==sum(a*b*z for a,z in zip(f,signs)),"critical_literal_forest_linear")
                check(quad<=4*c*c*4**(h-1),"critical_literal_forest_penalty")
                check(sum((a-b*z)**2 for a,z in zip(f,signs))==N*b*b+quad-2*linear,
                      "critical_literal_forest_loss")
                stats["critical_literal_forests"]+=1
            L0=N*b*b
            if L0>=1 and (4**(h-1))**2<=L0:
                Elinear=Q(0)
                for r in range(s0,en+1):
                    width=N//4**r
                    M=Q(sum(abs(2*j-width)*comb(width,j) for j in range(width+1)),2**width)
                    Elinear+=2*c*b*Q(1,2**r)*4**r*M
                gain=Elinear-4*c*c*4**(h-1)
                check(gain>=0 and 3*gain*gain>=c*c*h*h*L0,"critical_forest_expected_gain")

# Virtual exact critical packing for all logarithmic regimes: no raw label
# expansion or floating sqrt/log, including huge horizon magnitudes.
def floor4(x):
    assert x>=1
    return (x.bit_length()-1)//2

for H4 in list(range(64,129))+[160,256,512,1024]:
    for T in (4**(H4-1),2*4**(H4-1),4**H4-1):
        check(floor4(T)+1==H4,"critical_H")
        D=floor4(T//4)
        top=isqrt(T)
        candidates={H4+1,2*H4,top-1,top,T//2,T-1,T}
        candidates.update(H4*4**j+i for j in range(0,H4,2) for i in (-1,0,1)
                          if H4 < H4*4**j+i <= T)
        for L in sorted(candidates):
            if not H4<L<=T: continue
            if L<=top:
                B=Q(L,H4)
                h=max(1,floor4(B.numerator//B.denominator)//4)
                s0=floor4(L)
                if 4**s0<L: s0+=1
                K=(D-s0+1)//h
                check(1<=K<=H4,"critical_nonempty_packing")
                Li=Q(L,K)
                check(Li>=B>=1 and (4**(h-1))**2<=Li,"critical_packing_penalty")
                ends=[s0+(i+1)*h-1 for i in range(K)]
                check(ends[-1]<=D and sum(4**e for e in ends)<=T,"critical_packing_capacity")
                check(all(4**e>=Li for e in ends),"critical_packing_label_bound")
                check(64*h*h*K>=H4*max(1,floor4(L//H4)),
                      "critical_intermediate_rate")
                stats["critical_intermediate_ledgers"]+=1
            else:
                N=4**floor4(T)
                L0=min(L,N)
                h=max(1,floor4(L0)//4)
                check(1<=h<=floor4(T)+1,"critical_dense_interval")
                check(L0<=N<=T and 4*L0>=L,"critical_dense_budget")
                check((4**(h-1))**2<=L0,"critical_dense_penalty")
                check(256*h*h*L0>=L*H4*H4,"critical_dense_rate")
                stats["critical_dense_ledgers"]+=1

out={"controls":dict(sorted(count.items())),"total_controls":sum(count.values()),
     "literal_models":dict(sorted(stats.items())),"scope":"finite exact Fraction and integer controls; not a computer proof"}
print(json.dumps(out,sort_keys=True,indent=2))
