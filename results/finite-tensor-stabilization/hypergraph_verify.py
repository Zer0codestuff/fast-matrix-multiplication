from fractions import Fraction as Q
import itertools,json,random
def masks(k): return list(range(1,1<<k))
def valid_edges(k): return [s for s in masks(k) if s.bit_count()>=2]
def all_subsets(mask):
    s=mask
    while True:
        yield s
        if not s: break
        s=(s-1)&mask
def vec(graphs,S,V):
    return tuple(sum(w for e,w in g if e&S and e&(V^S)) for g in graphs)
def rank(c): return sum(1<<x for x in c)
def profiles(graphs,k):
    V=(1<<k)-1
    cuts={S:vec(graphs,S,V) for S in range(1<<k)}
    M=max(map(rank,cuts.values()))
    if M==len(graphs): return (0,0,0,Q(0))
    ncrit=split_checks=stars=0
    H=Q(0)
    for P in range(1,V):
        if rank(cuts[P])!=M: continue
        for C in all_subsets(V^P):
            if not C or cuts[C]!=cuts[P]: continue
            F=V^P^C
            ncrit+=1
            h=[]
            for g,cp in zip(graphs,cuts[P]):
                left={x:0 for x in masks(k) if x.bit_count()==1 and x&F}
                right=left.copy()
                z=0
                for e,w in g:
                    p=bool(e&P); c=bool(e&C); f=e&F
                    if p and c: z+=w
                    elif p and f: assert f.bit_count()==1; left[f]+=w
                    elif c and f: assert f.bit_count()==1; right[f]+=w
                    elif f: assert f.bit_count()<=1
                assert left==right
                h0=sum(left.values())
                assert z+h0==cp
                h.append(h0)
                stars+=sum(v>0 for v in left.values())
            for U in all_subsets(F):
                assert cuts[P|U]==cuts[P] and cuts[P|(F^U)]==cuts[P]
                split_checks+=1
            H=max(H,sum(Q((1<<cp)*hi,M) for cp,hi in zip(cuts[P],h)))
    return ncrit,split_checks,stars,H
def main():
    E3=valid_edges(3); E4=valid_edges(4)
    G3=[tuple((e,1) for j,e in enumerate(E3) if n>>j&1) for n in range(1<<len(E3))]
    G4=[tuple((e,1) for j,e in enumerate(E4) if n>>j&1) for n in range(1<<len(E4))]
    counts=[0,0,0,0]; stable=unstable=0
    def check(gs,k):
        nonlocal stable,unstable
        n,s,h,H=profiles(gs,k)
        counts[0]+=1; counts[1]+=n; counts[2]+=s; counts[3]+=h
        if H: unstable+=1
        else: stable+=1
    for g in G4: check([g],4)
    for g in G3:
        for h in G3: check([g,h],3)
    rng=random.Random(441282)
    for j in range(1024):
        k=4+j%3
        es=valid_edges(k)
        G=[tuple((e,rng.randint(1,3)) for e in es if rng.randrange(5)==0) for _ in range(1+j%4)]
        check(G,k)
    k4=tuple((e,1) for e in valid_edges(4) if e.bit_count()==2)
    assert profiles([k4+((31,1),)],5)[3]==0
    tri=((3,1),(5,1),(6,1))
    assert profiles([tri],3)[3]==1
    g1=((3,2),(5,1),(6,1),(7,1))
    g2=((3,1),(5,2),(6,1),(7,1))
    assert profiles([g1],3)[3] and profiles([g2],3)[3]
    assert profiles([g1,g2],3)[3]==0
    ntrim=0
    for den in range(2,26):
        for it in range(1,den):
            t=Q(it,den)
            for iu in range(it+1):
                u=Q(iu,den)
                for iv in range(it,den+1):
                    v=Q(iv,den); s=u+1-v
                    a=u/t; b=(1-v)/(1-t)
                    h2=8*t*(1-t) # delta omitted from homogeneous inequalities
                    assert a*a*h2<=8*u
                    assert b*b*h2<=8*(1-v)
                    assert (a+b)**2*h2<=16*s
                    ntrim+=1
    ntoll=0
    for x,y,C,g in itertools.product(range(1,9),repeat=4):
        delta=Q(x,11)**2; s=Q(y,13)**2
        cross=Q(x,11)*Q(y,13)
        assert C*cross-g*s <= Q(C*C,4*g)*delta
        ntoll+=1
    nlead=0
    for H,A,b,K in itertools.product(range(0,8),range(0,8),range(8,24),range(1,8)):
        t=Q(H,b)
        assert 0<=t<=1
        lo=H*t/2-(A+b)*t*t/4
        assert lo==Q(H*H,4*b)-Q(A*H*H,4*b*b)
        hi=Q(H*H,4*(b-K))
        assert lo<=hi and hi>=Q(H*H,4*b)
        nlead+=1
    print(json.dumps({"hypergraph_sum_cases":counts[0],"critical_partitions":counts[1],"all_middle_splits":counts[2],"positive_balanced_star_vertices":counts[3],"stable_cases":stable,"nonstable_cases":unstable,"trim_scalar_checks":ntrim,"quadratic_absorption_checks":ntoll,"leading_coefficient_checks":nlead},sort_keys=True,indent=2))
if __name__=="__main__":main()
