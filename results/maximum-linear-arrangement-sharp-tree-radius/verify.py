#!/usr/bin/env python3
"""Exact integer checks; small physical trees and large physical multiplicity formulas."""
from collections import Counter, defaultdict
from itertools import product, permutations, combinations
import json, random

rng = random.Random(2612301235)
checks = Counter()

def check(test, name):
    assert test, name
    checks[name] += 1

def levels(n, edges, bits):
    b = [0]*n
    for (u,v), bit in zip(edges,bits):
        if bit: b[u] += 1; b[v] -= 1
        else: b[u] -= 1; b[v] += 1
    return b

def spread_hist(c):
    total = pref = ans = 0
    for x,k in sorted(c.items()):
        assert k>=0
        ans += k*(x*total-pref)
        total += k; pref += k*x
    return ans

def tails_hist(c):
    n = sum(c.values()); p=sum(k for x,k in c.items() if x>0)
    m=sum(k for x,k in c.items() if x<0)
    S=U=D2=prev=0
    for d in sorted({abs(x) for x,k in c.items() if x and k}):
        dt=d-prev; allc=p+m; diff=p-m
        S += dt*(p*(n-p)+m*(n-m))
        U += dt*(2*n*allc-allc*allc)
        D2 += dt*diff*diff
        p -= c[d]; m -= c[-d]; prev=d
    assert p==m==0
    check(2*S==U-D2,'tail_squared_identity')
    check(S==spread_hist(c),'histogram_vs_sorted_pair_spread')
    return S,U,D2

def D_at(c,t):
    return sum(k for x,k in c.items() if x>=t)-sum(k for x,k in c.items() if x<=-t)

def dp(l, degrees):
    if not degrees and l<=1: return 2*l
    case=Counter(degrees); n=1+l+sum(degrees); da=l+len(degrees)
    leaves=l+sum(d-1 for d in degrees)
    best=-1
    hi=max([da,2]+degrees)
    for h in range(da//2+1):
        br=da-2*h
        states={(0,0,0,0,0):0}
        for d in range(hi,1,-1):
            new={}
            k=case[d]
            for (N,P,R,qp,lp),val in states.items():
                for nd in range(k+1):
                    for pd in range(min(k-nd,h-P)+1):
                        rd=k-nd-pd
                        p=P+pd+R-qp+(br>=d)
                        m=N+nd
                        dst=(N+nd,P+pd,R+rd,rd,lp+(d-1)*nd)
                        nv=val+p*(n-p)+m*(n-m)
                        new[dst]=max(new.get(dst,-1),nv)
                        checks['dp_actual_transitions']+=1
            states=new
        for (N,P,R,qp,lp),val in states.items():
            if P!=h: continue
            p=P+R-qp+lp+(br>=1); m=N+leaves-lp
            best=max(best,val+p*(n-p)+m*(n-m))
    assert best>=0
    return best

def groups_at_root(n,edges,a):
    adj=[[] for _ in range(n)]
    for u,v in edges: adj[u].append(v);adj[v].append(u)
    ds=[]; l=0
    for v in adj[a]:
        if len(adj[v])==1: l+=1
        else:
            if any(len(adj[w])!=1 for w in adj[v] if w!=a):return None
            ds.append(len(adj[v]))
    return l,ds

small_trees=0; brute_numberings=0; orientations=0; roots=0
for n in range(1,7):
    for parents in product(*(range(i) for i in range(1,n))):
        edges=[(p,i) for i,p in enumerate(parents,1)]; small_trees+=1
        oldmax=-1
        for bits in product((0,1),repeat=n-1):
            b=levels(n,edges,bits); orientations+=1
            check(sum(b)==0,'physical_orientation_zero_sum')
            S=sum(abs(x-y) for i,x in enumerate(b) for y in b[i+1:])
            check(S==tails_hist(Counter(b))[0],'literal_pair_vs_tail')
            order=sorted(range(n),key=lambda v:b[v]); label=[0]*n
            for i,v in enumerate(order,1):label[v]=i
            check(2*sum(label[v]*b[v] for v in range(n))==S,'sorted_linear_form')
            actual=sum(abs(label[u]-label[v]) for u,v in edges)
            check(2*actual>=S,'sorted_numbering_dominates_orientation')
            oldmax=max(oldmax,S)
            # Local strict-spread checks for actual edges, using center sign even at zero.
            deg=Counter(v for e in edges for v in e)
            for j,(u,v) in enumerate(edges):
                for a,w in ((u,v),(v,u)):
                    if deg[w]!=1 or deg[a]<2: continue
                    contribution=-b[w]
                    if (b[a]>=0 and contribution==-1) or (b[a]<=0 and contribution==1):
                        bb=list(bits);bb[j]^=1
                        check(spread_hist(Counter(levels(n,edges,bb)))>S,'physical_leaf_spread')
                if b[u]>=0 and b[v]<=0 and (b[u] or b[v]) and not bits[j]:
                    # Edge u->v disagrees with signs (+,-), also permissible at zero.
                    bb=list(bits);bb[j]^=1
                    check(spread_hist(Counter(levels(n,edges,bb)))>S,'physical_opposite_spread')
                if b[v]>=0 and b[u]<=0 and (b[v] or b[u]) and bits[j]:
                    bb=list(bits);bb[j]^=1
                    check(spread_hist(Counter(levels(n,edges,bb)))>S,'physical_opposite_spread')
        true=-1
        for pi in permutations(range(1,n+1)):
            brute_numberings+=1
            true=max(true,sum(abs(pi[u]-pi[v]) for u,v in edges))
        check(oldmax==2*true,'full_maximum_orientation_vs_numbering')
        for a in range(n):
            g=groups_at_root(n,edges,a)
            if g is not None:
                roots+=1
                check(dp(*g)==oldmax,'physical_radius_two_dp_vs_brute')

form_trials=0
for z in range(150):
    l=rng.randrange(5); ds=[rng.randrange(2,9) for _ in range(rng.randrange(1,8))]
    da=l+len(ds); best=-1
    for form in product(range(3),repeat=len(ds)):
        h=form.count(1); br=da-2*h
        if br<0: continue
        b=[br]+[-1]*l
        for d,f in zip(ds,form):
            b.append((-d,d,d-2)[f]); b.extend(([1] if f==0 else [-1])*(d-1))
        form_trials+=1
        check(sum(b)==0,'physical_radius_two_forms_zero_sum')
        best=max(best,spread_hist(Counter(b)))
    check(dp(l,ds)==best,'radius_two_dp_vs_exhaustive_forms')

# Generic versions of the literal gadget construction and the abstract count construction.
def params(r):
    s=2*(r+1); K=4+4*r
    C=s*((K+3)*(2*r+1)+3)
    Q=20*(K+5)*(C+s+1)+C+1
    M=100*(s+1)*(Q+K+4)
    L=10*(K+5)*(C*M+s+1)
    return s,K,C,Q,M,L

def spoke_degrees(r,occ):
    E=set(occ); K=4+4*r
    ds=[]
    for e in range(1,r+1):
        p=4+2*e; q=4+2*r+2*e
        ds.extend((p-(e in E),q-1+(e in E)))
    ds.append(K+2)
    return ds

def ghist(r,occ,M,sgn):
    J=(2*r+1)*M; H=2*J+3
    c=Counter({sgn*H:1,-sgn:J+2})
    for d in spoke_degrees(r,occ):
        c[-sgn*d]+=M; c[sgn]+=(d-1)*M
    return c

def ahist(s,L,sign=1):return Counter({sign*(L+s+1):1,-sign*(L+1):1,1:L,-1:L})

def add_scaled(c,d,k=1):
    for x,v in d.items(): c[x]+=k*v

def virtual(r,sets,M,L,sgns,a=1):
    occs=list(sets)+[tuple(range(1,r+1))]+[()]*(len(sets)+1)
    assert len(occs)==len(sgns)
    c=ahist(len(occs),L,a)
    for E,sigma in zip(occs,sgns):add_scaled(c,ghist(r,E,M,sigma))
    return +c

def literal(r,sets,M,L):
    es=[]; n=2; a=0;b=1;es.append((a,b)); roles={}
    def vertex(parent):
        nonlocal n
        v=n;n+=1;es.append((parent,v));return v
    LA=[vertex(a) for _ in range(L)]; LB=[vertex(b) for _ in range(L)]
    hubs=[]; gadgets=[]; spokes=[]; leaves=[]
    for E in list(sets)+[tuple(range(1,r+1))]+[()]*(len(sets)+1):
        h=vertex(a);hubs.append(h); g=[h]; local=[]; le=[]
        for d in spoke_degrees(r,E):
            for _ in range(M):
                w=vertex(h);wl=[vertex(w) for __ in range(d-1)]
                st=[w]+wl;local.append(st);g.extend(st)
        hl=[vertex(h) for _ in range((2*r+1)*M+2)];g.extend(hl)
        gadgets.append(g);spokes.append(local);leaves.append(hl)
    deg=Counter(v for e in es for v in e)
    return n,es,deg,LA,LB,hubs,gadgets,spokes,leaves

def signs_for(LA,LB,hubs,gadgets,spokes,leaves,n,hs,anchor=(1,-1),independent=False):
    sign=[0]*n; sign[:2]=anchor
    for v in LA:sign[v]=-anchor[0]
    for v in LB:sign[v]=-anchor[1]
    for h,g,sp,hl,sgn in zip(hubs,gadgets,spokes,leaves,hs):
        sign[h]=sgn
        for v in hl:sign[v]=-sgn
        for st in sp:
            s=rng.choice((-1,1)) if independent else -sgn
            sign[st[0]]=s
            for v in st[1:]:sign[v]=-s
    assert all(sign)
    return sign

def consistent_bits(es,sign,mismatch=0):
    out=[]
    for j,(u,v) in enumerate(es):
        if sign[u]!=sign[v]:out.append(int(sign[u]>0))
        elif ((j+mismatch)&1):out.append(int(sign[u]<0))
        else:out.append(int(sign[u]>0))
    return out

def actual_sign_check(b,sign): return all(x*s>0 for x,s in zip(b,sign))

# Literal expanded small full RXC3 example: counts independently generated from list of edges.
sets=((1,2,3),)*3; r=3; M=2; L=64
n,es,deg,LA,LB,hubs,gadgets,spokes,leaves=literal(r,sets,M,L)
check(len(es)==n-1,'physical_full_tree_edge_count')
# Vertices introduced with one edge to an earlier vertex, so actually connected/acyclic.
check(all(u<v for u,v in es),'physical_full_tree_parent_order')
check(n==sum(virtual(r,sets,M,L,[1]*len(hubs)).values()),'physical_vs_multiplicity_order')
LIT=0
for hs in product((-1,1),repeat=len(hubs)):
    sign=signs_for(LA,LB,hubs,gadgets,spokes,leaves,n,hs)
    b=levels(n,es,consistent_bits(es,sign)); check(actual_sign_check(b,sign),'literal_full_connector_sign')
    check(sum(b)==0,'literal_full_zero_sum')
    v=[sign[x]*deg[x] for x in range(n)]
    vh=virtual(r,sets,M,L,hs)
    check(Counter(v)==vh,'literal_full_virtual_degree_histogram')
    S=tails_hist(Counter(b))[0]; S0=tails_hist(vh)[0]
    check(sum(abs(x-y) for x,y in zip(b,v))<=2*len(hubs),'literal_full_connector_variation')
    check(abs(2*S-2*S0)<=4*len(hubs)*(n-1),'literal_full_objective_variation')
    LIT+=1

# Actual anchor and spoke sign-flips on a small standalone bank. This is a local
# normalization test, not an RXC3 instance. The chosen L meets the proof inequalities.
r=1; sets=((1,),); M=2
n0,es0,deg0,LA0,LB0,h0,g0,sp0,le0=literal(r,sets,M,1)
Nc=n0-4; K=4+4*r; L=10*(K+5)*(Nc+len(h0)+1)
n,es,deg,LA,LB,hubs,gadgets,spokes,leaves=literal(r,sets,M,L)
check(n-2*L-2==Nc,'physical_normalization_bank_order')
edgeidx={e:j for j,e in enumerate(es)}
for j in range(16):
    hs=[rng.choice((-1,1)) for _ in hubs]
    sign=signs_for(LA,LB,hubs,gadgets,spokes,leaves,n,hs,anchor=(1,1),independent=True)
    bits=consistent_bits(es,sign,j); b=levels(n,es,bits)
    check(actual_sign_check(b,sign),'physical_anchor_initial_signs')
    # Reverse exactly the B-star, then set connector A/B to agreement.
    bb=list(bits)
    for v in LB:bb[edgeidx[(1,v)]]^=1
    bb[edgeidx[(0,1)]]=1  # B negative -> A positive
    aft=levels(n,es,bb)
    check(aft[0]>0>aft[1],'physical_anchor_result_signs')
    check(spread_hist(Counter(aft))>spread_hist(Counter(b)),'physical_anchor_strict_gain')
    check(sum(abs(x) for x in aft)-sum(abs(x) for x in b)==2,'physical_anchor_absolute_gain')
    sign=signs_for(LA,LB,hubs,gadgets,spokes,leaves,n,hs,independent=True)
    bits=consistent_bits(es,sign,j); b=levels(n,es,bits)
    check(actual_sign_check(b,sign),'physical_spoke_initial_signs')
    candidates=[(h,st) for h,S in zip(hubs,spokes) for st in S if sign[h]==sign[st[0]]]
    if not candidates: continue
    h,st=candidates[j%len(candidates)]; w=st[0]
    bb=list(bits)
    for v in st[1:]:bb[edgeidx[(w,v)]]^=1
    bb[edgeidx[(h,w)]]=int(sign[h]>0)
    aft=levels(n,es,bb)
    check(aft[h]*sign[h]>0 and aft[w]*sign[w]<0,'physical_spoke_result_signs')
    check(sum(abs(x) for x in aft)-sum(abs(x) for x in b)==2,'physical_spoke_absolute_gain')
    check(sum(abs(x-y) for x,y in zip(aft,b))<=4*deg[w],'physical_spoke_variation')
    check(spread_hist(Counter(aft))>spread_hist(Counter(b)),'physical_spoke_strict_gain')
    # Count the actual change of pair spread against both anchor leaf banks.
    Z0=sum(max(1,abs(b[v])) for g in gadgets for v in g)
    Z1=sum(max(1,abs(aft[v])) for g in gadgets for v in g)
    check(2*L*(Z1-Z0)==4*L,'physical_spoke_anchor_leaf_exact_gain')

# Exact production multiplicities; evaluate every sign assignment to data hubs,
# and each possible number of positive indistinguishable companion hubs.
examples=[
 ((1,2,3),(1,2,4),(1,2,5),(3,4,6),(3,5,6),(4,5,6)),
 ((1,2,3),(1,2,4),(1,2,6),(3,4,5),(3,5,6),(4,5,6)),
 ((1,2,3),(1,2,4),(1,5,6),(2,5,6),(3,4,5),(3,4,6)),
 ((1,2,3),(1,2,5),(1,4,6),(2,4,6),(3,4,5),(3,5,6)),
 ((1,2,3),(1,2,6),(1,4,5),(2,4,5),(3,4,6),(3,5,6)),
]
# Three random regular degree-nine fixtures: one planted, two ordinary (possibly NO).
for trial in range(3):
    r=9
    if trial==0:
        ss=[]
        for _ in range(3):
            aa=list(range(1,r+1));rng.shuffle(aa)
            ss.extend(tuple(sorted(aa[j:j+3])) for j in range(0,r,3))
    else:
        while True:
            aa=list(range(1,r+1))*3;rng.shuffle(aa)
            ss=[tuple(sorted(aa[j:j+3])) for j in range(0,3*r,3)]
            if all(len(set(E))==3 for E in ss):break
    examples.append(tuple(ss))
reports=[]; profiles=0
for sets in examples:
    r=len(sets); check(r%3==0,'RXC3_rank')
    check(Counter(e for E in sets for e in E)==Counter({e:3 for e in range(1,r+1)}),'RXC3_regular_literal')
    cover=next((c for c in combinations(range(r),r//3) if len({e for i in c for e in sets[i]})==r),None)
    s,K,C,Q,M,L=params(r); J=(2*r+1)*M; H=2*J+3
    occs=list(sets)+[tuple(range(1,r+1))]
    gp=[ghist(r,E,M,1) for E in occs]; gn=[ghist(r,E,M,-1) for E in occs]
    cp=ghist(r,(),M,1); cn=ghist(r,(),M,-1)
    for E,g in zip(occs,gp):
        check(sum(g.values())==sum(cp.values()),'physical_multiplicity_same_size')
        check(sum(x*k for x,k in g.items())==1,'virtual_gadget_signed_degree_sum')
        check(D_at(g,1)==D_at(cp,1),'literal_leaf_count_cancellation')
        for e in range(1,r+1):
            p=4+2*e;q=4+2*r+2*e
            check(D_at(g,p)-D_at(cp,p)==M*(e in E),'literal_positive_occurrence_peak')
            check(D_at(g,q)-D_at(cp,q)==-M*(e in E),'literal_negative_occurrence_peak')
        check(D_at(g,K+1)==1-M,'literal_independent_guard')
    n=2+2*L+s*sum(cp.values()); Nc=n-2-2*L
    check(Nc<=C*M and n-1<=Q*M and L>10*(Nc+s+1),'production_size_guards')
    check(M*M>s+4*s*(n-1) and H>K+2,'production_gap_guards')
    U=tails_hist(virtual(r,sets,M,L,[1]*s))[1]
    check(0<=U<4*n*n,'production_threshold_magnitude')
    T=(U-M*M+3)//4; minD2=None; yesValue=None
    # A companion choice's signed histogram depends only on the count of positive signs.
    for sign in product((-1,1),repeat=r+1):
        base=ahist(s,L)
        for i,sigma in enumerate(sign):add_scaled(base,gp[i] if sigma>0 else gn[i])
        eq=[sum(sign[i] for i,E in enumerate(sets) if e in E)+sign[-1] for e in range(1,r+1)]
        possible=all(x==0 for x in eq)
        check(not possible or cover is not None,'sign_equations_vs_exact_cover')
        for h in range(r+2):
            c=base.copy();add_scaled(c,cp,h);add_scaled(c,cn,r+1-h);W=sum(sign)+2*h-(r+1)
            profiles+=1
            S,UU,D2=tails_hist(c)
            check(UU==U and sum(c.values())==n,'production_orientation_independent_degrees')
            check(D_at(c,K+1)==(1-M)*W,'production_guard_tail')
            for e in range(1,r+1):
                p=4+2*e;q=4+2*r+2*e
                check(D_at(c,p)==W*D_at(cp,p)+M*eq[e-1],'production_positive_tail')
                check(D_at(c,q)==W*D_at(cp,q)-M*eq[e-1],'production_negative_tail')
            if minD2 is None or D2<minD2:minD2=D2
            if cover is None:
                check(D2>=2*M*M,'production_NO_virtual_gap_all_sign_counts')
                check(2*S+4*s*(n-1)<U-M*M,'production_NO_actual_upper_all_sign_counts')
            if possible and W==0:
                check(D2==s,'production_YES_virtual_anchor_only')
                check(2*S-4*s*(n-1)>U-M*M,'production_YES_actual_lower')
                # Actual orientation with same signs, every connector aligned with hub.
                hp=sign.count(1)+h; a=L+s+1; cact=c.copy(); cact[a]-=1;cact[a-2*hp]+=1
                check(sum(x*k for x,k in cact.items())==0,'production_actual_connector_zero_sum')
                SA=tails_hist(cact)[0]
                check(abs(2*SA-2*S)<=4*s*(n-1),'production_actual_connector_spread_bound')
                check(SA%2==0 and SA//2>=T,'production_actual_YES_integer_witness')
                yesValue=SA//2
    check((yesValue is not None)==(cover is not None),'production_exact_cover_equivalence')
    reports.append(dict(r=r,sets=sets,has_cover=cover is not None,cover=cover,M=M,L=L,n=n,T=T,
                        min_virtual_D2=minD2,actual_yes_orientation_value=yesValue))

result=dict(scope='exact controls, not a proof by enumeration',small_trees=small_trees,
            brute_numberings=brute_numberings,small_orientations=orientations,
            radius_two_roots=roots,radius_two_form_trials=form_trials,
            physical_full_sign_profiles=LIT,production_sign_count_profiles=profiles,
            production=reports,checks=dict(sorted(checks.items())),total_checks=sum(checks.values()))
print(json.dumps(result,sort_keys=True,indent=2))
