"""Deterministic finite rational checks of the stated probability identities."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb
import hashlib,json

def main():
    count=Counter()
    dig=hashlib.sha256()
    def check(kind, cond):
        assert cond, kind
        count[kind]+=1
    # Fixed scalar supports and integer masses. Literal ordered tuples.
    supports=((0,1),(0,1,3),(0,2,7),(0,1,3,9),(1,3,4))
    for xs in supports:
        mass=tuple(range(1,len(xs)+1))
        M=sum(mass)
        for N in range(2,7):
            records=[]
            for tup in product(range(len(xs)),repeat=N):
                ww=1
                for i in tup: ww*=mass[i]
                records.append((tuple(xs[i] for i in tup),ww))
            for den in (1,2,3):
                for num in range(den+1,N*den):
                    total_mass=0; raw_w=0; last_w=0; zero_m=0
                    bysum=Counter()
                    for xx,m in records:
                        total_mass+=m; U=sum(xx)
                        win=tuple(num*x>den*U for x in xx)
                        W=sum(win); raw_w+=m*W; last_w+=m*win[-1]
                        check("strict_coordinate_count",num>=den*W)
                        if U==0:
                            check("zero_sum",W==0)
                            zero_m+=m
                            continue
                        left=sum(num*x for x,ok in zip(xx,win) if not ok)
                        left+=sum(num*x-den*U for x,ok in zip(xx,win) if ok)
                        check("literal_deficit_identity",left==(num-den*W)*U)
                        x=xx[-1]; Y=U-x
                        gnum=num*x-den*U*win[-1]
                        check("nonnegative_ratio_gap",gnum>=0)
                        check("strict_target_predicate",win[-1]==(den*Y<(num-den)*x))
                        if win[-1]:
                            check("strict_margin_formula",gnum==(num-den)*x-den*Y)
                            for w2 in (1,2,3,5,8):
                                if 2*((num-den)*x-den*Y)>=den*w2:
                                    check("successful_margin_lower",2*num*x*gnum>=den*den*U*w2)
                                    check("margin_fraction",F(gnum,den*U)>=F(den*w2,2*num*x))
                        else:
                            check("failure_ratio_formula",gnum==num*x)
                        bysum[U]+=m*gnum
                    check("product_mass",total_mass==M**N)
                    check("exchangeability",raw_w==N*last_w)
                    lhs=F(num,den*N)-F(last_w,total_mass)
                    rhs=F(num*zero_m,den*N*total_mass)+sum((F(z,den*U*total_mass) for U,z in bysum.items()),F(0))
                    check("integrated_ratio_identity",lhs==rhs)
                    dig.update(f"{xs},{N},{num}/{den}:{lhs}\n".encode())
    # Fixed nonuniform scalar increments: literal subsets by level (no search or
    # optimized witnesses). The resulting event counts verify both parts of (10).
    for m in range(1,7):
        for ww in product((1,2,3),repeat=m):
            level=[Counter() for _ in range(m+1)]
            for mask in range(1<<m):
                j=mask.bit_count()
                v=sum(x for i,x in enumerate(ww) if mask>>i&1)
                level[j][v]+=1
                count["literal_subset_sums"]+=1
            for j in range(m+1):
                check("layer_cardinality",sum(level[j].values())==comb(m,j))
            amin=min(ww)
            for z in range(-1,sum(ww)+2):
                for d in range(1,m+1):
                    w=d*amin
                    above=[sum(n for v,n in C.items() if v>z-w) for C in level]
                    tail=[sum(n for v,n in C.items() if v>=z) for C in level]
                    for j in range(m):
                        check("upward_level_fraction",above[j]*comb(m,j+1)<=above[j+1]*comb(m,j))
                    for j in range(m-d+1):
                        for l in range(j+d,m+1):
                            check("margin_upper_shadow_fraction",above[j]*comb(m,l)<=tail[l]*comb(m,j))
                        for a in (1,2):
                            weights=[a**i*(3-a)**(m-i) for i in range(m+1)]
                            left=F(sum(tail[i]*weights[i] for i in range(m+1)),3**m)
                            lower_event=F(sum(above[i]*weights[i] for i in range(m+1)),3**m)
                            top0=F(sum(comb(m,i)*weights[i] for i in range(j+1,m+1)),3**m)
                            top1=F(sum(comb(m,i)*weights[i] for i in range(j+d,m+1)),3**m)
                            check("exact_layer_tail_inequality",left>=top1*(lower_event-top0))
                    dig.update(f"{ww},{z},{d}:{above},{tail}\n".encode())
    # Two-point law expected-success / size-biased binomial identity, with
    # explicit fixed rational masses (not fitted parameters).
    for N in (2,3,4,7,10,20,50,100,200):
        for D,a in ((2,1),(3,1),(3,2),(5,1),(5,2),(5,4),(17,1),(17,8),(17,16)):
            masses=[comb(N,h)*a**h*(D-a)**(N-h) for h in range(N+1)]
            small=[comb(N-1,h)*a**h*(D-a)**(N-1-h) for h in range(N)]
            check("binomial_mass",sum(masses)==D**N)
            for den in (1,2,3):
                for num in range(den+1,N*den):
                    lower=sum(h*masses[h] for h in range(N+1) if den*h<num)
                    upper=sum(h*masses[h] for h in range(N+1) if den*h>=num)
                    m1=sum(small[h] for h in range(N) if den*(h+1)>=num)
                    check("size_biased_binomial_tail",upper==N*a*m1)
                    check("binary_law_deficit",F(num,den)-F(lower,D**N)==F(num,den)-F(N*a,D)+F(N*a*m1,D**N))
            dig.update(f"{N},{D},{a}:{sum(masses)}\n".encode())
    print(json.dumps({"checks":dict(sorted(count.items())),"total":sum(count.values()),
                      "ordered_evidence_sha256":dig.hexdigest(),"status":"PASS"},sort_keys=True,indent=2))
if __name__=="__main__":
    main()
