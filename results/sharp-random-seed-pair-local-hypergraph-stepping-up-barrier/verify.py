#!/usr/bin/env python3
"""Exact finite certificate for the binary pair-local Ramsey method frontier."""
import functools
import itertools as it
import json
import sys

ROWS = [[4,4,133,106,0,29059],[4,4,137,106,0,29059],[4,4,106,133,0,16487],[4,4,106,137,0,16487],[4,32,149,82,0,29063],[4,32,149,98,0,29063],[4,32,70,169,0,16483],[4,32,74,169,0,16483],[4,36,133,102,0,30979],[4,36,74,153,0,18659],[32,4,169,70,0,1656],[32,4,169,74,0,1656],[32,4,82,149,0,16280],[32,4,98,149,0,16280],[32,32,145,86,0,3704],[32,32,161,86,0,3704],[32,32,86,145,0,14232],[32,32,86,161,0,14232],[32,36,161,102,0,1784],[32,36,82,153,0,14104],[36,4,153,74,0,3704],[36,4,102,133,0,16280],[36,32,153,82,0,3704],[36,32,102,161,0,16280],[36,36,153,66,0,3704],[36,36,129,102,1,16280],[36,36,102,129,0,16280],[36,36,66,153,1,3704]]
FAN = (36,36,102,129)
Z = (0,0)


def code(x,y,z):
    return 4*x+2*y+z


def table(e,f):
    return e if e==f else 2+e


def contained(a,b):
    return all(x & y == x for x,y in zip(a,b))


def blocked_uniform(a,b):
    return all((a >> code(r,r,l) & 1) or (b >> code(l,l,r) & 1)
               for l,r in it.product(range(2),repeat=2))


def seed_dict(levels,bits):
    return {p:b for p,b in zip(it.combinations(sorted(levels),2),bits)}


def color(seed,a,b):
    assert a!=b
    return seed[min(a,b),max(a,b)]


def instantiate(labels, leaves, D):
    """Node paths use 0=right, 1=left. Words use coordinate 1 for right."""
    out=[]
    for leaf in leaves:
        w=[0]*D
        for depth,d in enumerate(leaf):
            w[labels[leaf[:depth]]]=1-d
        out.append(tuple(w))
    # No merging of distinct leaves.
    assert len(set(out))==len(out)
    return out


def delta(a,b):
    return max(i for i,(x,y) in enumerate(zip(a,b)) if x!=y)


def key4(words,seed):
    """Physical adjacent splits -> (table number, bit position).
       Balanced tables 4 for left<right, 5 for left>right, 6 for equality."""
    a,b,c,d=sorted(words,key=lambda w:w[::-1])
    u,v,w=delta(a,b),delta(b,c),delta(c,d)
    assert u!=v and v!=w
    if u<v>w:
        if u==w:
            return 6,color(seed,v,u)
        return (4 if u<w else 5),code(color(seed,v,u),color(seed,v,w),color(seed,u,w))
    if u>v>w:
        levels=(u,v,w); e,f=0,0
    elif u<v<w:
        levels=(w,v,u); e,f=1,1
    else:
        assert u>v<w and u!=w
        if u>w:
            levels=(u,w,v);e,f=0,1
        else:
            levels=(w,u,v);e,f=1,0
    a,b,c=levels
    assert a>b>c
    return table(e,f),code(color(seed,a,b),color(seed,a,c),color(seed,b,c))


def masks4(keys):
    out=[0]*4
    for t,b in keys:
        assert t<4
        out[t] |= 1<<b
    return tuple(out)


def comb_tree(dirs):
    p=(); labels={}; leaves=[]
    for i,d in enumerate(dirs):
        labels[p]=len(dirs)-i
        leaves.append(p+(1-d,))
        p=p+(d,)
    labels[p]=0
    leaves.extend([p+(0,),p+(1,)])
    return labels,leaves


def exact_forbidden():
    out=set(); mono=set();physical=0
    for dirs in it.product(range(2),repeat=3):
        lab,leaves=comb_tree(dirs)
        words=instantiate(lab,leaves,4)
        for bits in it.product(range(2),repeat=6):
            seed=seed_dict(range(4),bits)
            abstract=[]
            for i,j,k in it.combinations(range(4),3):
                a,b,c=3-i,3-j,3-k
                abstract.append((table(dirs[i],dirs[j]),
                      code(color(seed,a,b),color(seed,a,c),color(seed,b,c))))
            expected=masks4(abstract)
            actual=masks4(key4(q,seed) for q in it.combinations(words,4))
            assert expected==actual
            physical+=5
            out.add(expected)
            if dirs==(0,0,0):
                mono.add(expected[0])
    return sorted(out),sorted(mono),physical


def exact_cover(forbidden,mono_forbid):
    # The bit at position i is a member of the finite set {0,...,65535}.
    N=1<<16
    ALL=(1<<N)-1
    bits=[int(("1"*(1<<j)+"0"*(1<<j))*(N//(2<<j)),2) for j in range(16)]
    @functools.lru_cache(None)
    def up(mask):
        result=ALL
        for j in range(16):
            if mask>>j&1:
                result &= bits[j]
        return result
    @functools.lru_cache(None)
    def down(mask):
        result=ALL
        for j in range(16):
            if not (mask>>j&1):
                result &= ALL^bits[j]
        return result

    no_uniform=ALL
    for l,r in it.product(range(2),repeat=2):
        no_uniform &= bits[code(r,r,l)] | bits[8+code(l,l,r)]
    monos=[m for m in range(256) if not any(f&m==f for f in mono_forbid)]
    assert len(monos)==34 and 0 in monos
    # Certify every row and its maximality in all 32 positions.
    for m,n,a,b,d,F in ROWS:
        R=(m,n,a,b)
        assert m and n and blocked_uniform(a,b)
        assert not any(contained(f,R) for f in forbidden)
        for i,k in it.product(range(4),range(8)):
            if R[i]>>k&1:
                continue
            trial=list(R);trial[i]|=1<<k
            assert any(contained(f,trial) for f in forbidden)
    assert len(set(tuple(r[:4]) for r in ROWS))==28

    total=0; pairs=0;nonempty=0;coverage_rows=0
    for M,N in it.product((m for m in monos if m),(m for m in monos if m)):
        bad=0
        for m,n,a,b in forbidden:
            if M&m==m and N&n==n:
                bad |= up(a+256*b)
        survivors=(ALL^bad)&no_uniform
        covered=0
        for m,n,a,b,d,F in ROWS:
            if m&M==M and n&N==N:
                covered |= down(a+256*b)
                coverage_rows+=1
        assert survivors & (ALL^covered)==0
        pairs+=1;nonempty+=bool(survivors)
        total+=survivors.bit_count()
    assert pairs==33**2
    return dict(possible_monotone_tables=monos,monotone_pairs=pairs,
                nonempty_survivor_pairs=nonempty,
                remaining_rules=total,listed_maximal_rules=len(ROWS),
                coverage_row_uses=coverage_rows)


def template_reader(mask):
    assert 0<=mask<2**15
    pairs=list((i,j) for i in range(5) for j in range(i,5))
    return {p:mask>>k&1 for k,p in enumerate(pairs)}


def exact_templates():
    count=0
    for *R,d,mask in ROWS:
        F=template_reader(mask)
        for i,s,q,t in it.product(range(5),repeat=4):
            if not (i<=s<=q<=t and q-s<=1):
                continue
            p=code(F[i,s],F[i,t],F[q,t])
            e,f=(d+i)%2,(d+q)%2
            assert R[table(e,f)]>>p&1==0
            count+=1
    return count


@functools.lru_cache(None)
def shapes(n):
    if n==1:return (None,)
    return tuple((a,b) for i in range(1,n)
                 for a in shapes(i) for b in shapes(n-i))


def paths(shape,p=()):
    if shape is None:return [],[p]
    # shape[0] is left and shape[1] right.
    a,b=paths(shape[0],p+(1,))
    c,d=paths(shape[1],p+(0,))
    return [p]+a+c,b+d


def exact_fan_physical():
    assignments=cases=quads=equal=0
    for shape in shapes(5):
        internal,leaves=paths(shape)
        assert len(internal)==4 and len(leaves)==5
        for values in it.product(range(4),repeat=4):
            lab=dict(zip(internal,values))
            if any(p and lab[p]>=lab[p[:-1]] for p in internal):
                continue
            assignments+=1
            words=instantiate(lab,leaves,4)
            levels=sorted(set(values))
            for bits in it.product(range(2),repeat=len(levels)*(len(levels)-1)//2):
                seed=seed_dict(levels,bits)
                keys=[key4(q,seed) for q in it.combinations(words,4)]
                assert not all(t<4 and FAN[t]>>b&1 for t,b in keys)
                quads+=len(keys);cases+=1
                equal+=sum(t==6 for t,b in keys)
    assert len(shapes(5))==14 and equal>0
    return dict(tree_shapes=14,level_assignments=assignments,
                physical_five_leaf_cases=cases,physical_quartets=quads,
                physical_equal_level_quartets=equal)


def exact_peak_witnesses():
    """For each child-label order, 2+3 or 3+2, and inner direction,
       realize every pair-colour assignment and check the physical 5 keys."""
    cases=quads=0
    for order,small,inner in it.product(range(2),repeat=3):
        # small=1 means left side has 2; small=0 means right side has 2.
        big=1-small
        # top a=3, small split b, large top c, large child d<c.
        if (order==0)==(small==1): # b below both c,d exactly in these cases.
            b,c,d=0,2,1
        else:
            b,c,d=2,1,0
        lab={():3,(small,):b,(big,):c,(big,inner):d}
        leaves=[(small,0),(small,1),(big,1-inner),(big,inner,0),(big,inner,1)]
        words=instantiate(lab,leaves,4)
        for bits in it.product(range(2),repeat=6):
            P=seed_dict(range(4),bits)
            # Omit each leaf. Omitting either from the small side gives comb.
            keys=[key4([w for i,w in enumerate(words) if i!=omit],P)
                  for omit in range(5)]
            comb=(table(big,inner),code(color(P,3,c),color(P,3,d),color(P,c,d)))
            assert keys[:2]==[comb,comb]
            def peak(e):
                left,right=(b,e) if small==1 else (e,b)
                t=4 if left<right else 5
                assert t==4+order
                return(t,code(color(P,3,left),color(P,3,right),color(P,left,right)))
            assert keys[2]==peak(d)
            assert keys[3:]==[peak(c),peak(c)]
            cases+=1;quads+=5
    # Independently check the finite partial-matching logical consequence used
    # in the written argument, after excluding universally-red mixed bits.
    logical=0;matches=0
    for S in range(1,16):
        cells=[(l,r) for l,r in it.product(range(2),repeat=2) if S>>(2*l+r)&1]
        if len(set(l for l,r in cells))<len(cells) or len(set(r for l,r in cells))<len(cells):
            continue
        matches+=1
        safeL={l for l,r in cells};safeR={r for l,r in cells}
        for A,B in it.product(range(256),repeat=2):
            # A is mixed right-left, B is mixed left-right.
            if any(A>>code(r,r,z)&1 for r in safeR for z in range(2)):continue
            if any(B>>code(l,l,z)&1 for l in safeL for z in range(2)):continue
            if any(all(T>>code(v,v,z)&1 for z in range(2))
                   for T in (A,B) for v in range(2)):continue
            assert any((l,r) not in cells and not (A>>code(r,r,l)&1)
                       and not(B>>code(l,l,r)&1) for l,r in it.product(range(2),repeat=2))
            logical+=1
    return dict(physical_two_three_cases=cases,physical_two_three_quartets=quads,
                partial_matchings=matches,logical_mixed_table_cases=logical)


def exact_alt_paths():
    counts=[]
    for start in range(2):
        n=7; dirs=[(start+i)%2 for i in range(n-1)]
        C=[[0]*n for _ in range(n)]
        attempted=0;checked=0;valid_prefix=[0]*n
        def extend(k):
            nonlocal attempted,checked
            if k==n:return True
            for bits in it.product(range(2),repeat=k):
                attempted+=1
                for i,v in enumerate(bits):C[i][k]=v
                ok=True
                for i,j in it.combinations(range(k),2):
                    checked+=1
                    if FAN[table(dirs[i],dirs[j])]>>code(C[i][j],C[i][k],C[j][k])&1:
                        ok=False;break
                if ok:
                    valid_prefix[k]+=1
                    if extend(k+1):return True
            return False
        assert not extend(1)
        counts.append(dict(start=start,attempted_vectors=attempted,
                           actual_triple_checks=checked,valid_prefixes=valid_prefix))
    return counts


def phases(word):
    if not word:return []
    out=[0]
    for i in range(1,len(word)):
        out.append(out[-1]+(word[i]!=word[i-1]))
    return out


def exact_physical_templates():
    """Realize the 28 templates at height 6, all possible internal split
       configurations: one literal quartet per comparable triple and per
       incomparable pair. Any other leaves with the same splits give same key."""
    stats=[]
    h=6
    for *R,d,mask in ROWS:
        F=template_reader(mask)
        internal={()}
        for j in range(1,h+1):
            for suffix in it.product(range(2),repeat=j-1):
                w=(d,)+suffix
                if phases(w)[-1]<5:internal.add(w)
        lab={};leaves=[]
        def walk(p):
            if p not in internal:
                leaves.append(p);return
            walk(p+(1,));walk(p+(0,))
            lab[p]=len(lab)
        walk(())
        assert len(lab)==len(internal) and len(leaves)==len(lab)+1
        words=instantiate(lab,leaves,len(lab))
        W=dict(zip(leaves,words))
        def leaf(p):
            return next(W[v] for v in leaves if v[:len(p)]==p)
        P={}
        nodes=sorted(internal,key=lambda p:(len(p),p))
        for a,b in it.combinations(nodes,2):
            if b[:len(a)]==a:
                f=phases(b)
                col=F[f[len(a)],f[-1]]
            else:col=0
            P[min(lab[a],lab[b]),max(lab[a],lab[b])]=col
        comparable=balance=0
        for a,b in it.combinations(nodes,2):
            if b[:len(a)]==a:
                for c in nodes:
                    if len(c)<=len(b) or c[:len(b)]!=b:continue
                    quartet=[leaf(a+(1-b[len(a)],)),leaf(b+(1-c[len(b)],)),
                             leaf(c+(0,)),leaf(c+(1,))]
                    key=key4(quartet,P)
                    want=(table(b[len(a)],c[len(b)]),
                          code(color(P,lab[a],lab[b]),color(P,lab[a],lab[c]),color(P,lab[b],lab[c])))
                    assert key==want and R[key[0]]>>key[1]&1==0
                    comparable+=1
            else:
                quartet=[leaf(a+(0,)),leaf(a+(1,)),leaf(b+(0,)),leaf(b+(1,))]
                key=key4(quartet,P)
                assert key[0] in (4,5)
                balance+=1
        stats.append(dict(rule=R,start=d,template=mask,internal_nodes=len(lab),
                          leaves=len(leaves),physical_caterpillar_triples=comparable,
                          physical_balanced_pairs=balance))
    return stats


def main():
    forbidden,mono,physical=exact_forbidden()
    evidence=dict(forbidden_cases=512,distinct_required_four_masks=len(forbidden),
                  physical_five_leaf_comb_quartets=physical,
                  exact_cover=exact_cover(forbidden,mono),
                  phase_cells=exact_templates(),
                  balanced_support=exact_peak_witnesses(),
                  fan_physical=exact_fan_physical(),
                  alternating=exact_alt_paths(),
                  physical_templates=exact_physical_templates())
    print(json.dumps(evidence,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
