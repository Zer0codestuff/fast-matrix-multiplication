#!/usr/bin/env python3
"""Exact native trace-free bilinear replay for the induced-matching compiler."""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt
from random import Random
import json


def prime_atleast(x):
    x=max(2,x)
    while any(x%d==0 for d in range(2,isqrt(x)+1)):
        x+=1
    return x


def proper_code(D,d):
    code=[0,(1<<D)-1]
    for z in range(1<<D):
        if all((z^w).bit_count()>=d for w in code):
            code+=[z^w for w in code]
    assert 0 in code and (1<<D)-1 in code
    assert all((z^w).bit_count()>=d for z in code for w in code if w!=z)
    return code


def ams(C,D,d,N,seed):
    X=list(product(range(C),repeat=D))
    Random(seed).shuffle(X)
    X=X[:N]
    base=proper_code(D,d)
    truncated={h:[z&((1<<h)-1) for z in base] for h in range(D-d+1,D+1)}
    assert all(len(set(v))==len(base) for v in truncated.values())
    M=defaultdict(list)
    for i,a in enumerate(X):
        for j,b in enumerate(X):
            different=[(x,y) for x,y in zip(a,b) if x!=y]
            if len(different)<=D-d:continue
            data=tuple((min(x,y),max(x,y)) for x,y in zip(a,b))
            orientation=sum((x>y)<<r for r,(x,y) in enumerate(different))
            key=data,min(orientation^z for z in truncated[len(different)])
            M[key].append((i,j))
    good={(i,j) for i,a in enumerate(X) for j,b in enumerate(X)
          if sum(x!=y for x,y in zip(a,b))>D-d}
    assert good=={e for group in M.values() for e in group}
    for group in M.values():
        assert len(group)<=len(base)
        assert all((x,w) not in good for x,y in group for z,w in group if x!=z)
    return list(M.values()),len(base)


def partition_binary(n,mask):
    e={(i,j) for i,j in product(range(n),repeat=2) if mask>>(i*n+j)&1}
    M=[]
    for i,j in sorted(e):
        for group in M:
            if all((i,v) not in e and (u,j) not in e for u,v in group):
                group.append((i,j));break
        else:M.append([(i,j)])
    return M


def compiler(n,k,match):
    good={e for group in match for e in group}
    assert sum(map(len,match))==len(good)
    allcells=set(product(range(n),repeat=2))
    bad=allcells-good
    terms=[]
    def gate(A,B):
        assert all(v in (-1,1) for v in A.values())
        assert all(v in (-1,1) for v in B.values())
        terms.append((A,B,Counter()))
        return len(terms)-1
    where={}
    local_tables=[]
    for x,y in sorted(bad):
        for a,b in product(range(k),repeat=2):
            g=gate({(x,a):1},{(y,b):1})
            where[(x,a,y,b)]=g
            if a==b:terms[g][2][(x,y)]=1
    paid_diag=len(terms)
    sharing=0
    for group in match:
        m=len(group)
        rr=[x for x,y in group];cc=[y for x,y in group]
        assert len(set(rr))==len(set(cc))==m
        assert all((x,y) in bad for r,x in enumerate(rr) for s,y in enumerate(cc) if r!=s)
        q=prime_atleast(max(1+isqrt(m-1),k-1))
        keys={g:tuple((i//q+g*(i%q))%q for i in range(m)) for g in range(1,k)}
        bank={}
        for g in keys:
            for val in sorted(set(keys[g])):
                positions=[i for i in range(m) if keys[g][i]==val]
                u=gate({(rr[i],g):1 for i in positions},{(cc[i],g):1 for i in positions})
                sharing+=1
                bank[(g,val)]=u
                for i in positions:terms[u][2][group[i]]=1
        for j,target in enumerate(group):
            comp={i:[g for g,row in keys.items() if row[i]==row[j]]
                  for i in range(m) if i!=j}
            assert all(len(v)<2 for v in comp.values())
            A={(rr[j],0):1};B={(cc[j],0):1}
            for i,gs in comp.items():
                if gs:
                    g=gs[0];A[(rr[i],g)]=-1;B[(cc[i],g)]=1
            P=gate(A,B)
            terms[P][2][target]=1
            # Compute exact monomial residual from literal gate expansion.
            residual=Counter()
            for u in [P]+[bank[(g,keys[g][j])] for g in keys]:
                v,w,_=terms[u]
                for (x,a),z in v.items():
                    for (y,b),t in w.items():residual[(x,a,y,b)]+=z*t
            x,y=target
            for g in range(k):residual[(x,g,y,g)]-=1
            for mon,t in residual.items():
                if t:
                    assert t in (-1,1) and mon in where
                    terms[where[mon]][2][target]-=t
        local_tables.append((m,q))
    assert len(terms)==k*k*len(bad)+len(good)+sharing
    assert all(all(t in (-1,1) for t in C.values()) for A,B,C in terms)
    return terms, (len(good),len(bad),len(match),sharing), local_tables


def check_tape(n,k,tape):
    out=defaultdict(Counter)
    coeff_updates=0
    for A,B,C in tape:
        for (x,a),s in A.items():
            for (y,b),t in B.items():
                for (u,v),e in C.items():
                    out[(u,v)][(x,a,y,b)]+=s*t*e
                    coeff_updates+=1
    for x,y in product(range(n),repeat=2):
        assert {z:t for z,t in out[(x,y)].items() if t}=={(x,g,y,g):1 for g in range(k)}
    return n**4*k*k,coeff_updates


def ordered_blocks(n,k,tape,seed):
    rng=Random(seed)
    def atom():return tuple(rng.randrange(-4,5) for i in range(4))
    A={(x,g):atom() for x,g in product(range(n),range(k))}
    B={(y,g):atom() for y,g in product(range(n),range(k))}
    def add(U,V,s=1):return tuple(a+s*b for a,b in zip(U,V))
    def mul(U,V):
        return tuple(sum(U[2*i+l]*V[2*l+j] for l in (0,1))
                     for i,j in product(range(2),repeat=2))
    zero=(0,0,0,0)
    C={z:zero for z in product(range(n),repeat=2)}
    for X,Y,Z in tape:
        u=v=zero
        for j,s in X.items():u=add(u,A[j],s)
        for j,s in Y.items():v=add(v,B[j],s)
        w=mul(u,v)
        for j,s in Z.items():C[j]=add(C[j],w,s)
    for x,y in C:
        expected=zero
        for g in range(k):expected=add(expected,mul(A[x,g],B[y,g]))
        assert C[(x,y)]==expected
    return n*n*4


def exact_numeric():
    # F and G are the two paper bounds raised to the sixth power.
    F_num,F_den=6**6*59**5,5**5*60**6
    G_num,G_den=6**6,5**5*2**6
    for a,b in [(F_num,F_den),(G_num,G_den)]:
        assert a**220*60**(6*13)<b**220
    assert 13*34>2*220
    assert 59>12
    return 2


def main():
    counts=Counter()
    for mask in range(512):
        n,k=3,3
        m=partition_binary(n,mask)
        tape,_,_=compiler(n,k,m)
        a,b=check_tape(n,k,tape)
        counts["literal_ordered_brent_positions"]+=a
        counts["actual_term_expansion_updates"]+=b
        counts["complete_small_graphs"]+=1
    hamming=[]
    for C,D,d,n,k,seed in [(3,3,1,27,5,21),(3,4,2,36,6,32),(4,4,2,25,7,3),(4,3,1,16,3,12)]:
        m,cs=ams(C,D,d,n,seed)
        tape,summary,details=compiler(n,k,m)
        a,b=check_tape(n,k,tape)
        counts["literal_ordered_brent_positions"]+=a
        counts["actual_term_expansion_updates"]+=b
        counts["noncommuting_block_entries"]+=ordered_blocks(n,k,tape,seed)
        hamming.append({"alphabet":C,"dimension":D,"distance":d,"side":n,"width":k,
                        "gates":len(tape),"code_size":cs,"coverage":list(summary)})
    counts["exact_exponent_inequalities"]=exact_numeric()
    print(json.dumps({"checks":dict(counts),"hamming_controls":hamming},sort_keys=True))


if __name__=="__main__":main()
