"""Exact incidence/low-list regression, standard library only."""
import random, json
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import reduce
from fractions import Fraction
from math import factorial

rng=random.Random(587589)

def rank2(v):
    piv={}
    for x in v:
        while x:
            j=x.bit_length()-1
            if j in piv:x^=piv[j]
            else:piv[j]=x;break
    return len(piv)

def span2(b):
    ans=[0]
    for v in b:ans=ans+[a^v for a in ans]
    return set(ans)

def affine_list_fixture():
    checked=0;good=0;lists=0;nonzero_low=0;deficient=0
    for K in range(5,12):
        for t in range(1,8):
            for _ in range(20):
                b=[rng.randrange(1<<K) for _ in range(t)]
                cutoff=rng.randrange(1,min(4,K)+1)
                d=(t+3)//4
                vals=[]
                for a in range(1<<t):
                    v=0
                    for i,x in enumerate(b):
                        if (a>>i)&1:v^=x
                    vals.append(v)
                coeffs=[i for i,v in enumerate(vals) if v.bit_count()<=cutoff]
                checked+=1
                if rank2(coeffs)>=d:continue
                good+=1
                E=set(vals)
                D=rank2(b)
                assert D>=t-d+1
                if D<t:deficient+=1
                if any(v and v.bit_count()<=cutoff for v in E):nonzero_low+=1
                assert len(E)==1<<D
                seen=set()
                for x in range(1<<K):
                    if x in seen:continue
                    V={x^a for a in E}
                    seen.update(V)
                    light={a for a in V if 2*a.bit_count()<cutoff}
                    assert len(light)<=1<<(d-1)
                    lists+=1
    # Deliberately nontrivial: a kernel line and one low output line.
    b=[1]+[sum(1<<j for j in range(1+5*i,1+5*(i+1))) for i in range(7)]
    b.append(b[-1]);t=len(b);d=(t+3)//4;cutoff=4
    vals=[]
    for a in range(1<<t):
        v=0
        for i,x in enumerate(b):
            if (a>>i)&1:v^=x
        vals.append(v)
    low_coeff=[i for i,v in enumerate(vals) if v.bit_count()<=cutoff]
    assert rank2(low_coeff)==2<d and rank2(b)==8
    for _ in range(40):
        shift=rng.randrange(1<<36)
        V={shift^v for v in vals}
        assert sum(2*v.bit_count()<cutoff for v in V)<=1<<(d-1)
        lists+=1
    return dict(column_sets=checked,good_sets=good,rank_deficient_good_sets=deficient,
                nonzero_low_good_sets=nonzero_low,affine_lists=lists,
                constructed_nontrivial_example=True)

def entropy_prod(records,cond,joint):
    cc=Counter(cond(x) for x in records)
    jc=Counter(joint(x) for x in records)
    ans=Fraction(1)
    for n in cc.values():ans*=n**n
    for n in jc.values():ans/=n**n
    return ans

def multinomial(c):
    ret=factorial(sum(c))
    for j in c:ret//=factorial(j)
    return ret

def local_type():
    masks=[[(0,0),(0,1),(1,0)],[(0,0),(0,1),(1,0),(1,1),(2,2)]]
    all_edges=list(product(range(3),repeat=2))
    masks += [sorted(rng.sample(all_edges,rng.randrange(2,7))) for _ in range(10)]
    cases=0;types=0;cover_groups=0;rows=0;cols=0;chain_comparisons=0;tensor_tests=0
    for mask in masks:
        r=len(mask)
        for l in (2,3,4):
            ts=defaultdict(list)
            for w in product(range(r),repeat=l):
                c=tuple(w.count(i) for i in range(r))
                ts[c].append(w)
            ar=lambda w:tuple(mask[i][0] for i in w)
            br=lambda w:tuple(mask[i][1] for i in w)
            total_groups=[]
            for counts,T in ts.items():
                types+=1
                n=len(T)
                rep=T[0]
                parts=defaultdict(list)
                for x in rep:parts[rng.randrange(3)].append(x)
                conditions=[tuple(p.count(j) for j in range(r)) for p in parts.values()]
                blocks=[ts0 for c in conditions for ts0 in [[w for w in product(range(r),repeat=sum(c))
                                     if tuple(w.count(j) for j in range(r))==c]]]
                Coh={tuple(x for block in bb for x in block) for bb in product(*blocks)}
                assert Coh<=set(T)
                assert len(Coh)==reduce(lambda x,y:x*y,(multinomial(c) for c in conditions),1)
                ap=bp=1
                for c in conditions:
                    A=Counter();B=Counter()
                    for i,k in enumerate(c):
                        A[mask[i][0]]+=k;B[mask[i][1]]+=k
                    ap*=multinomial(tuple(A.values()));bp*=multinomial(tuple(B.values()))
                assert len({ar(w) for w in Coh})==ap
                assert len({br(w) for w in Coh})==bp
                remains=set(T);groups=[]
                perms=list(permutations(range(l)))
                while remains:
                    g=max(({tuple(y[i] for i in p) for y in Coh}&remains for p in perms),key=len)
                    assert g
                    assert len(g)<=len(Coh) and len({ar(w) for w in g})<=ap and len({br(w) for w in g})<=bp
                    remains-=g;groups.append(g);cover_groups+=1
                assert sum(len(g) for g in groups)==n
                total_groups+=groups
                rows+=sum(len({ar(w) for w in g}) for g in groups)
                cols+=sum(len({br(w) for w in g}) for g in groups)
                rec=[(u,w) for u,g in enumerate(groups) for w in g]
                # entropy necessity: E=exp(n H) as a rational number.
                Hu_x=entropy_prod(rec,lambda z:z[0],lambda z:z)
                chain=Fraction(1);chain_a=Fraction(1);chain_b=Fraction(1)
                for j in range(l):
                    chain*=entropy_prod(rec,lambda z:(z[0],z[1][:j]),lambda z:(z[0],z[1][:j+1]))
                    chain_a*=entropy_prod(rec,lambda z:(z[0],z[1][:j],br(z[1])[j]),
                                                lambda z:(z[0],z[1][:j+1]))
                    chain_b*=entropy_prod(rec,lambda z:(z[0],z[1][:j],ar(z[1])[j]),
                                                lambda z:(z[0],z[1][:j+1]))
                assert chain==Hu_x
                HA_given_B=entropy_prod(rec,lambda z:(z[0],br(z[1])),lambda z:z)
                HB_given_A=entropy_prod(rec,lambda z:(z[0],ar(z[1])),lambda z:z)
                assert chain_a>=HA_given_B and chain_b>=HB_given_A
                gjA=sum(len({ar(w) for w in g}) for g in groups)
                gjB=sum(len({br(w) for w in g}) for g in groups)
                assert Fraction(n**n,1)/HB_given_A<=gjA**n
                assert Fraction(n**n,1)/HA_given_B<=gjB**n
                chain_comparisons+=5
                cases+=1
            # Explicit two-block tensor on small full partitions.
            if l==2:
                rr=sum(len({ar(w) for w in g}) for g in total_groups)
                cc=sum(len({br(w) for w in g}) for g in total_groups)
                rr2=cc2=mass=0
                for g1,g2 in product(total_groups,repeat=2):
                    g={x+y for x,y in product(g1,g2)}
                    rr2+=len({ar(w) for w in g})
                    cc2+=len({br(w) for w in g})
                    mass+=len(g)
                assert (rr2,cc2)==(rr**2,cc**2)
                assert mass==r**(2*l)
                tensor_tests+=1
    return dict(mask_families=len(masks),type_cases=cases,types=types,groups=cover_groups,
                row_incidence=rows,col_incidence=cols,exact_entropy_comparisons=chain_comparisons,
                tensor_partition_tests=tensor_tests)

if __name__=="__main__":
    print(json.dumps(dict(low_list=affine_list_fixture(),mask_entropy=local_type()),indent=2))

