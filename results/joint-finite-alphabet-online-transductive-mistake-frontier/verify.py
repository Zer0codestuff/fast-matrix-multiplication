"""Finite exact combinatorial checks, not a practical learner."""
import itertools as it
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction

counts = Counter()

def paths_of(d):
    return [tuple((1 << h) + (leaf >> (d-h)) for h in range(d))
            for leaf in range(1 << d)]

def class_of(d, K, pairs, off):
    paths = paths_of(d)
    m = (1 << d)-1
    rows = []
    for i, path in enumerate(paths):
        row = tuple(pairs[v-1][(i >> (d-1-path.index(v))) & 1]
                    if v in path else off(i,v,K)
                    for v in range(1,m+1))
        rows.append(row)
    assert len(set(rows)) == 1 << d
    for i,path in enumerate(paths):
        assert all(rows[i][v-1] == pairs[v-1][(i >> (d-1-j)) & 1]
                   for j,v in enumerate(path))
        counts["prescribed_leaf_paths"] += 1
    return rows,paths

def rank_and_bayes(weighted):
    # Input: distinct symbol tapes and their exact masses, same length.
    if not weighted or not next(iter(weighted)):
        return 0,Fraction(0)
    groups=defaultdict(dict)
    for tape,mass in weighted.items():
        groups[tape[0]][tape[1:]]=mass
    rec=[rank_and_bayes(g) for g in groups.values()]
    ranks=sorted((r for r,z in rec),reverse=True)
    rank=ranks[0] if len(ranks)==1 else max(ranks[0],ranks[1]+1)
    masses=[sum(g.values()) for g in groups.values()]
    bayes=sum(masses)-max(masses)+sum(z for r,z in rec)
    counts["exact_game_rank_and_bayes_nodes"] += 1
    return rank,bayes

def schedule(rows, paths, K, M, eps):
    N=len(rows)
    d=len(paths[0])
    seq=[]
    live=[(tuple(range(N)),0,())]
    done=[]
    charged=[]
    essential=[]
    n_b=0
    while live:
        F,f,h=live[0]
        v=next(x for x in paths[F[0]] if x not in seq)
        j=paths[F[0]].index(v)
        assert all(paths[i][:j+1]==paths[F[0]][:j+1] for i in F)
        charged.append((v,h))
        seq.append(v)
        next_states=[]
        branch_here=False
        for F,f,h in live:
            assert f<M and len(F)>1
            g=defaultdict(list)
            for i in F:
                g[rows[i][v-1]].append(i)
            a=sorted(g,key=lambda y:(-len(g[y]),y))
            dominant=len(g[a[0]]) >= (1-eps)*len(F)
            if dominant:
                a=a[:1]
            else:
                branch_here=True
                n_b+=1
                assert len(a)>=2
                a=a[:2]
                for y in a:
                    assert len(g[y])*(K-1)>=eps*len(F)
                    counts["top_two_survival_guards"]+=1
            for y in a:
                FF=tuple(g[y]); ff=f+int(not dominant); hh=h+(y,)
                assert FF == tuple(i for i,row in enumerate(rows)
                                   if tuple(row[x-1] for x in seq)==hh)
                assert FF
                counts["actual_version_space_transitions"]+=1
                if ff==M or len(FF)==1:
                    done.append((FF,ff,hh))
                else:
                    next_states.append((FF,ff,hh))
        if branch_here:
            essential.append(len(seq)-1)
        live=next_states
    assert len(set(seq))==len(seq)
    assert len(done)==n_b+1
    assert len(done)<=2**M and len(seq)<=d*len(done)
    assert len(essential)<=min(n_b,2**M-1)
    charges=Counter()
    for v,h in charged:
        c=next(j for j,(_,_,hh) in enumerate(done) if hh[:len(h)]==h)
        assert all(v in paths[i] for i in done[c][0])
        charges[c]+=1
        counts["terminal_path_charges"] += 1
    assert all(c<=d for c in charges.values())
    weights=defaultdict(Fraction)
    expected=Fraction(0)
    for F,f,h in done:
        assert len(F)>=N*(1-eps)**len(seq)*(eps/(K-1))**f
        if eps==Fraction(1,4*d*2**M) and N*Fraction(3,4)*(eps/(K-1))**M>1:
            assert f==M
            counts["nonpremature_terminal_guards"]+=1
        full=tuple(rows[F[0]][v-1] for v in seq)
        assert full[:len(h)]==h
        selected=tuple(full[i] for i in essential)
        mass=Fraction(1,2**f)
        weights[selected]+=mass
        expected+=mass*f
        counts["terminal_full_and_projected_tapes"]+=1
    assert sum(weights.values())==1
    rank,bayes=rank_and_bayes(weights)
    assert rank>=min(f for _,f,_ in done)
    assert bayes>=expected/2
    counts["scheduler_instance_checks"]+=1

# Every free completion of depth two for two, three, or four categories;
# vary every ordered distinct edge pair as a distinct finite configuration.
for K in (2,3,4):
    p=list(it.permutations(range(K),2))
    if K==4:
        pairbanks=[((0,1),(u,v),(1,3)) for u,v in p]
    else:
        pairbanks=it.product(p,repeat=3)
    for pairs in pairbanks:
        for rest in it.product(range(K),repeat=4):
            rows,paths=class_of(2,K,pairs,lambda i,v,k:rest[i])
            for M,eps in ((1,Fraction(1,4)),(2,Fraction(1,3)),(3,Fraction(1,4*2*8))):
                schedule(rows,paths,K,M,eps)
# Interior and minority profiles on deeper trees, literal deterministic tables.
for d in (3,4,5,6):
    for K in (2,3,4,5,9,16,32):
        p=list(it.permutations(range(K),2))
        for t in range(8):
            pairs=tuple(p[(v*v+3*t*v+t)%len(p)] for v in range(1,2**d))
            rows,paths=class_of(d,K,pairs,lambda i,v,k:(i*i+3*v*i+v*v+t*(i+v+1))%k)
            for M in (1,2,3,4):
                schedule(rows,paths,K,M,Fraction(1,4*d*2**M))
                schedule(rows,paths,K,M,Fraction(1,3))

# Positive survival guards in literal larger classes.
for d in (8,9,10):
    for K in (2,3,4):
        pairs=tuple(((v*v)%K,((v*v)%K+1)%K) for v in range(1,2**d))
        rows,paths=class_of(d,K,pairs,lambda i,v,k:(i*i+3*v*i+v*v+i//7)%k)
        schedule(rows,paths,K,1,Fraction(1,8*d))

def direction(v,u):
    # Edge bit from v toward strict descendant u, or None.
    if u<=v: return None
    while u//2>v: u//=2
    return u%2 if u//2==v else None

def block_mistakes(row,rows,order):
    seen={}
    known=None
    mistakes=0
    for t,v in enumerate(order):
        if known is not None:
            pred=rows[known][v-1]
        elif v in seen:
            pred=seen[v]
        else:
            pred=next((direction(v,u) for u in order[:t]
                       if direction(v,u) is not None),None)
            if pred is None:
                pred=next((direction(v,u) for u in order[t+1:]
                           if direction(v,u) is not None),0)
        y=row[v-1]
        mistakes+=int(y!=pred)
        if known is None and y>=2:
            known=y-2
            assert row==rows[known]
        elif known is None:
            seen[v]=y
        counts["finite_block_predictions"]+=1
    assert mistakes<=2
    counts["finite_block_realizable_tapes"]+=1

for q in (1,2,3,4,5):
    rows,paths=class_of(q,(1<<q)+2,[(0,1)]*((1<<q)-1),lambda i,v,k:2+i)
    domain=tuple(range(1,1<<q))
    if q<=3:
        orders=it.chain.from_iterable(it.permutations(domain,r) for r in range(1,len(domain)+1))
    else:
        # Distinct and repeated deterministic order stress.
        orders=(tuple(sorted(domain,key=lambda v:((v*v+2*t*v+t)%97,v)))+tuple(domain[(j*t+2)%len(domain)] for j in range(2*t%9))
                for t in range(1,65))
    for order in orders:
        for row in rows:
            block_mistakes(row,rows,order)
    if q<=2:
        for n in range(1,6):
            for order in it.product(domain,repeat=n):
                for row in rows:
                    block_mistakes(row,rows,order)

# Literal distinct projected threshold traces, prediction with majority.
for d in (1,2,3):
    domain=range(1,2**d)
    rows=[tuple(int(v<=k) for v in domain) for k in range(2**d)]
    for T in range(1,5):
        for order in it.product(domain,repeat=T):
            tapes=sorted({tuple(row[v-1] for v in order) for row in rows})
            assert len(tapes)<=T+1
            for truth in tapes:
                F=tapes
                mistakes=0
                for i,y in enumerate(truth):
                    pred=max((0,1),key=lambda lab:sum(t[i]==lab for t in F))
                    FF=[t for t in F if t[i]==y]
                    if pred!=y:
                        mistakes+=1
                        assert 2*len(FF)<=len(F)
                    F=FF
                    counts["threshold_predictions"]+=1
                assert 2**mistakes<=T+1
                counts["threshold_realizable_tapes"]+=1

# Pure integer parameter guards include large ranges and endpoint alphabets.
for d in list(range(1,4097))+[2**j-1 for j in range(13,91)]+[2**j for j in range(13,91)]:
    for K in (2,3,4,5,8,9,16,17,257,1025,2**32+1, 2**128):
        L=(K-1).bit_length()
        for T in (1,2,3,7,31,255,2047,2**20,2**48,2**100):
            M=min(math.isqrt(d)//16,d//(16*L),(T+1).bit_length()-1)
            assert 2**M-1<=T
            if M:
                assert d>=256 and 256*M*M<=d and 16*M*L<=d
                # A slightly stronger wholly integral majorant of (4)'s log debit.
                debit=M*M+M*((4*d-1).bit_length()+(K-2).bit_length())
                assert 2*debit<d
                counts["positive_m_integer_survival_guard"]+=1
            # Integer lower bound on 1 + min(sqrt(d), d/log K, log(T+1)).
            # Upper approximations to each term give an entirely integer test.
            ceil_root=math.isqrt(d-1)+1
            floor_log_K=K.bit_length()-1
            b=(T+1-1).bit_length()
            u_upper=min(ceil_root,(d+floor_log_K-1)//floor_log_K,b)
            assert 70*max(1,M)>=1+u_upper
            counts["joint_parameter_guards"]+=1
        if K>=4:
            q=(K-2).bit_length()-1
            assert 2+2**q<=K and q>=1
            assert 2*((d+q-1)//q) <= 6*(1+Fraction(d,(K-1).bit_length()))
            counts["alphabet_block_budget_guards"]+=1

print(json.dumps({"checks":dict(sorted(counts.items())), "total":sum(counts.values())},sort_keys=True,indent=2))
