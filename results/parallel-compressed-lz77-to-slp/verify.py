#!/usr/bin/env python3
"""Exact serial physical oracle. No timings and no probabilistic fingerprints."""
from bisect import bisect_right
from collections import Counter
import json
import random

stats = Counter()

def ck(flag, key):
    assert flag, key
    stats[key] += 1

class Arena:
    def __init__(self):
        self.b = []
        # list: (leaf_handle or None, left,right, length, max constituent, height)
        self.l = [(None, 0, 0, 0, 0, 0)]

    def blen(self, v):
        return self.b[v][1]

    def llen(self, u):
        return self.l[u][3]

    def mx(self, u):
        return self.l[u][4]

    def literal(self, sym):
        self.b.append(["lit", 1, sym])
        return len(self.b) - 1

    def ext(self, a, b):
        assert a < b
        self.b.append(["ext", b-a, a, b])
        return len(self.b) - 1

    def leaf(self, v):
        self.l.append((v, 0, 0, self.blen(v), self.blen(v), 0))
        return len(self.l)-1

    def cat(self, x, y):
        if not x:
            return y
        if not y:
            return x
        self.l.append((None, x, y, self.llen(x)+self.llen(y),
                       max(self.mx(x),self.mx(y)),
                       1+max(self.l[x][5],self.l[y][5])))
        return len(self.l)-1

    def cat_many(self, seq):
        seq = [x for x in seq if x]
        while len(seq)>1:
            seq = [self.cat(seq[i],seq[i+1]) if i+1<len(seq) else seq[i]
                   for i in range(0,len(seq),2)]
        return seq[0] if seq else 0

    def cat_base(self, x, y):
        self.b.append(["cat", self.blen(x)+self.blen(y), x, y])
        return len(self.b)-1

    def list_cut(self, u, t):
        """(before, after, cut_handle/local_pos), with whole constituents only."""
        assert 0<=t<=self.llen(u)
        if t==0:
            return (0,u,None)
        if t==self.llen(u):
            return (u,0,None)
        h,x,y,_,_,_=self.l[u]
        if h is not None:
            return (0,0,(h,t))
        a=self.llen(x)
        if t==a:
            return (x,y,None)
        if t<a:
            p,q,mid=self.list_cut(x,t)
            return p,self.cat(q,y),mid
        p,q,mid=self.list_cut(y,t-a)
        return self.cat(x,p),q,mid

    def max_split(self,u):
        """Leftmost maximum constituent, not just an equal ID elsewhere."""
        h,x,y,_,_,_=self.l[u]
        if h is not None:
            return 0,h,0
        if self.mx(x)>=self.mx(y):
            p,h,q=self.max_split(x)
            return p,h,self.cat(q,y)
        p,h,q=self.max_split(y)
        return self.cat(x,p),h,q

    def atom(self,u):
        assert u
        p,h,q=self.max_split(u)
        length=self.llen(u)
        ck(self.llen(p)+self.blen(h)+self.llen(q)==length, "atom_length")
        ck(max(self.mx(p),self.mx(q))*2<=length, "atom_other_half")
        self.b.append(["atom",length,u,h,p,q])
        return len(self.b)-1

    def bind(self,u,v):
        ck(self.b[u][0]=="ext" and self.blen(u)==self.blen(v) and u!=v,
           "literal_alias_binding")
        self.b[u]=["alias",self.blen(u),v]

    def snapshot(self):
        B=len(self.b)
        row=[]
        for v in range(B):
            e=self.b[v]
            k,N=e[:2]
            if k in ("lit","ext"):
                j=None
            elif k=="alias":
                j=(e[2],0,0)
            elif k=="cat":
                x,y=e[2:]
                j=(x,0,self.leaf(y)) if self.blen(x)>=self.blen(y) else (y,self.leaf(x),0)
            else:
                assert k=="atom"
                j=tuple(e[3:])
            if j:
                h,p,q=j
                ck(self.blen(h)+self.llen(p)+self.llen(q)==N,
                   "physical_heavy_edge_length")
                ck(max(self.mx(p),self.mx(q))*2<=N, "physical_light_half")
            row.append(j)
        T=[row]
        # True pointer-doubling of the snapshot's physical base heavy forest.
        for _ in range(1,(B+1).bit_length()+1):
            last=T[-1]; nxt=[]
            for v,j in enumerate(last):
                if not j or not last[j[0]]:
                    nxt.append(None)
                    continue
                h,p,q=j
                h2,p2,q2=last[h]
                p3=self.cat(p,p2);q3=self.cat(q2,q)
                ck(self.blen(h2)+self.llen(p3)+self.llen(q3)==self.blen(v),
                   "jump_length")
                ck(max(self.mx(p3),self.mx(q3))*2<=self.blen(v),
                   "jump_light_half")
                nxt.append((h2,p3,q3))
            T.append(nxt)
        # No path in a DAG on B vertices can contain 2^bit_length(B+1) edges.
        ck(not any(T[-1]),"heavy_forest_acyclic")
        stats["snapshots"]+=1
        stats["snapshot_base_slots"]+=B
        return T

    def split_base(self,v,t,T):
        N=self.blen(v)
        assert 0<=t<=N
        P=[]; S=[]
        while True:
            if t==0:
                S.append(self.leaf(v));break
            if t==self.blen(v):
                P.append(self.leaf(v));break
            # A freshly generated fragment does not occur in the prior snapshot.
            if v<len(T[0]):
                for row in reversed(T):
                    rec=row[v]
                    if rec is not None:
                        h,p,q=rec
                        a=self.llen(p);b=self.llen(q)
                        stats["jump_inspections"]+=1
                        if a<=t<=self.blen(v)-b:
                            P.append(p);S.append(q)
                            t-=a;v=h
                            stats["jump_taken"]+=1
                if t==0 or t==self.blen(v):
                    continue
            e=self.b[v];k,Nv=e[:2]
            if k=="ext":
                a,b=e[2:]
                ck(0<t<b-a,"interior_external_cut")
                P.append(self.leaf(self.ext(a,a+t)))
                S.append(self.leaf(self.ext(a+t,b)))
                break
            if k=="cat":
                x,y=e[2:]
                if t==self.blen(x):
                    P.append(self.leaf(x));S.append(self.leaf(y));break
                if t<self.blen(x):
                    S.append(self.leaf(y));v=x
                else:
                    P.append(self.leaf(x));t-=self.blen(x);v=y
            elif k=="atom":
                p,q,mid=self.list_cut(e[2],t)
                P.append(p);S.append(q)
                if mid is None:
                    break
                v,t=mid
                stats["macro_light_descents"]+=1
            else:
                raise AssertionError(("nonlight",k,v,t))
            ck(self.blen(v)*2<=Nv,"split_light_half")
        p=self.cat_many(P);q=self.cat_many(list(reversed(S)))
        ck(self.llen(p)+self.llen(q)==N,"split_total")
        stats["physical_split_paths"]+=1
        return p,q

    def slice(self,v,l,r,T):
        assert 0<=l<r<=self.blen(v)
        p,_=self.split_base(v,r,T)
        ck(self.llen(p)==r,"slice_prefix_length")
        _,q,mid=self.list_cut(p,l)
        if mid is not None:
            w,t=mid
            _,tail=self.split_base(w,t,T)
            q=self.cat(tail,q)
        ck(self.llen(q)==r-l,"slice_length")
        stats["slices"]+=1
        return q

    def bank(self,P):
        P=tuple(sorted(set(P)))
        ids=[self.ext(a,b) for a,b in zip(P,P[1:])]
        return P,ids,self.cat_many([self.leaf(v) for v in ids])

    def bank_range(self,bank,a,b):
        if a==b:return 0
        P,_,M=bank
        assert P[0]<=a<b<=P[-1]
        assert a in P and b in P
        p,_,mid=self.list_cut(M,b-P[0]);assert mid is None
        _,q,mid=self.list_cut(p,a-P[0]);assert mid is None
        ck(self.llen(q)==b-a,"bank_range_length")
        return q

    def at_origin(self,v,i):
        """Independent raw descent, no heavy edges or jump tables."""
        assert 0<=i<self.blen(v)
        steps=0
        while True:
            steps+=1
            assert steps<=len(self.b)+1
            e=self.b[v];k,N=e[:2]
            if k=="lit":
                return ("lit",e[2])
            if k=="ext":
                return ("ext",v,i,e[2]+i)
            if k=="alias":
                v=e[2]
            elif k=="cat":
                x,y=e[2:]
                if i<self.blen(x):v=x
                else:i-=self.blen(x);v=y
            elif k=="atom":
                u=e[2]
                while True:
                    h,x,y,_,_,_=self.l[u]
                    if h is not None:
                        v=h;break
                    if i<self.llen(x):u=x
                    else:i-=self.llen(x);u=y
            else:
                raise AssertionError(k)

    def verify_block(self,block,raw):
        if raw is None:return
        a,b,v,_,_=block
        for i in range(b-a):
            orig=self.at_origin(v,i)
            val=orig[1] if orig[0]=="lit" else raw[orig[3]]
            ck(val==raw[a+i],"symbolic_character")

    def initial(self,a,phrase):
        if phrase[0]=="L":
            v=self.literal(phrase[1]);bank=self.bank([0,a])
            return (a,a+1,v,bank,1)
        s,m=phrase[1:]
        p=a-s;assert 0<=s<a and m>0
        q,r=divmod(m,p)
        if m<=p:
            bank=self.bank([0,a,s,s+m])
            v=self.atom(self.bank_range(bank,s,s+m))
        else:
            bank=self.bank([0,a,s,s+r])
            unit=self.atom(self.bank_range(bank,s,a));res=None
            k=q
            while k:
                if k&1:res=unit if res is None else self.cat_base(res,unit)
                k//=2
                if k:unit=self.cat_base(unit,unit)
            v=res
            if r:
                v=self.cat_base(v,self.atom(self.bank_range(bank,s,s+r)))
            stats["self_overlap_phrases"]+=1
        ck(self.blen(v)==m,"base_phrase_length")
        ck(len(bank[0])<=4,"initial_bank_4")
        return (a,a+m,v,bank,1)

    def prepare_merge(self,L,R,T,raw):
        a,c,v,LB,k1=L
        c2,b,w,RB,k2=R
        assert c==c2
        # The independent pre-binding cut-origin oracle calculates the additive
        # endpoint set directly, not from any fragments emitted by split().
        P=set(LB[0])
        for t in RB[0]:
            if t<a:
                P.add(t)
            elif a<t<c:
                x=self.at_origin(v,t-a-1)
                y=self.at_origin(v,t-a)
                if x[0]==y[0]=="ext" and x[1]==y[1] and x[2]+1==y[2]:
                    P.add(y[3])
        # Snapshot queries create only temporary fragment terminals and lists.
        fresh=len(self.b)
        repl=[]
        for x,y in zip(RB[0],RB[0][1:]):
            pieces=[]
            if x<a:
                pieces.append(self.leaf(self.ext(x,min(a,y))))
            if y>a:
                pieces.append(self.slice(v,max(a,x)-a,y-a,T))
            u=self.cat_many(pieces)
            ck(self.llen(u)==y-x,"right_primitive_replacement_length")
            repl.append(u)
        tmp=list(range(fresh,len(self.b)))
        for u in tmp:
            ck(self.b[u][0]=="ext","only_temporary_bases_from_slices")
            _,_,x,y=self.b[u]
            ck(x in P and y in P,"mapped_endpoint_membership")
        # No old physical node bound until every merge in a level is prepared.
        return (L,R,tuple(sorted(P)),repl,tmp)

    def finish_merge(self,prepared,raw):
        L,R,P,repl,tmp=prepared
        a,c,v,LB,k1=L
        _,b,w,RB,k2=R
        k=k1+k2
        ck(len(P)<=len(LB[0])+len(RB[0]) and len(P)<=4*k,
           "additive_bank_bound")
        bank=self.bank(P)
        for u in LB[1]+tmp:
            _,_,x,y=self.b[u]
            self.bind(u,self.atom(self.bank_range(bank,x,y)))
        for u,X in zip(RB[1],repl):
            self.bind(u,self.atom(X))
        root=self.cat_base(v,w)
        block=(a,b,root,bank,k)
        ck(self.blen(root)==b-a,"combined_block_length")
        self.verify_block(block,raw)
        stats["block_merges"]+=1
        return block

    def convert(self,phrases,raw=None):
        blocks=[];a=0
        for p in phrases:
            B=self.initial(a,p)
            blocks.append(B)
            self.verify_block(B,raw);a=B[1]
        while len(blocks)>1:
            T=self.snapshot()
            ready=[self.prepare_merge(blocks[i],blocks[i+1],T,raw)
                   for i in range(0,len(blocks)-1,2)]
            nxt=[self.finish_merge(x,raw) for x in ready]
            if len(blocks)%2:nxt.append(blocks[-1])
            blocks=nxt
        assert blocks[0][3][0]==(0,)
        ck(all(e[0]!="ext" for e in self.b),"no_external_terminal")
        root=blocks[0][2]
        return root

    def ordinary(self,root):
        T=self.snapshot();B=len(self.b)
        RHS=[]
        for v in range(B):
            p=[];q=[];u=v
            for row in reversed(T):
                j=row[u]
                if j is not None:
                    u,l,r=j;p.append(l);q.append(r)
            ck(self.b[u][0]=="lit","final_heavy_path_literal")
            l=self.cat_many(p);r=self.cat_many(list(reversed(q)))
            ck(self.llen(l)+1+self.llen(r)==self.blen(v),"final_replacement_length")
            ck(max(self.mx(l),self.mx(r))*2<=self.blen(v),"final_all_light_half")
            RHS.append((l,self.b[u][2],r))
        # Emit actual ordinary binary rules in postorder. List leaves are
        # direct Y_base pointers, not rules with a unit-length edge.
        rules=[];ids={};listids={};litids={}
        def literal(s):
            if s not in litids:
                litids[s]=len(rules);rules.append(("L",s,1,0))
            return litids[s]
        def join(x,y):
            if x is None:return y
            if y is None:return x
            length=rules[x][2]+rules[y][2];depth=1+max(rules[x][3],rules[y][3])
            i=len(rules)
            ck(x<i and y<i and rules[x][2]<length and rules[y][2]<length,
               "ordinary_topological_binary")
            rules.append(("C",(x,y),length,depth));return i
        def emit_list(u):
            if not u:return None
            if u not in listids:
                h,x,y,_,_,_=self.l[u]
                listids[u]=emit_base(h) if h is not None else join(emit_list(x),emit_list(y))
            return listids[u]
        def emit_base(v):
            if v not in ids:
                l,c,r=RHS[v]
                ids[v]=join(join(emit_list(l),literal(c)),emit_list(r))
                ck(rules[ids[v]][2]==self.blen(v),"ordinary_each_base_length")
            return ids[v]
        # Explicitly emit every base's actual replacement, even unused ones.
        for v in range(B):emit_base(v)
        stats["ordinary_rules"]+=len(rules)
        stats["base_nodes"]+=len(self.b)
        stats["immutable_list_nodes"]+=len(self.l)-1
        stats["max_derivation_depth"]=max(stats["max_derivation_depth"],rules[ids[root]][3])
        stats["max_macro_list_height"]=max(stats["max_macro_list_height"],max(a[5] for a in self.l))
        return rules,ids,ids[root]

def expand_raw(phrases):
    out=[]
    for p in phrases:
        if p[0]=="L":out.append(p[1]);continue
        s,m=p[1:]
        for j in range(m):out.append(out[s+j])
    return "".join(out)

def oracle_positions(phrases):
    starts=[];n=0
    for p in phrases:
        starts.append(n);n+=1 if p[0]=="L" else p[2]
    def at(i):
        assert 0<=i<n
        while True:
            j=bisect_right(starts,i)-1
            p=phrases[j]
            if p[0]=="L":return p[1]
            a=starts[j];s,m=p[1:]
            i=s+(i-a)%(a-s)
    return n,at

def ord_at(R,v,i):
    assert 0<=i<R[v][2]
    while R[v][0]=="C":
        x,y=R[v][1]
        if i<R[x][2]:v=x
        else:i-=R[x][2];v=y
    return R[v][1]

def run_case(phrases,small,seed=0):
    raw=expand_raw(phrases) if small else None
    n,oracle=oracle_positions(phrases)
    A=Arena();v=A.convert(phrases,raw)
    R,ids,root=A.ordinary(v)
    ck(R[root][2]==n,"final_root_length")
    if small:
        vals=[]
        for k,arg,length,_ in R:
            vals.append(arg if k=="L" else vals[arg[0]]+vals[arg[1]])
            ck(len(vals[-1])==length,"ordinary_explicit_rule_len")
        ck(vals[root]==raw,"entire_literal_expansion")
        # Independent actual old syntax expansions for every base node.
        from functools import lru_cache
        @lru_cache(None)
        def bv(u):
            e=A.b[u];k,N=e[:2]
            if k=="lit":return e[2]
            if k=="alias":return bv(e[2])
            if k=="cat":return bv(e[2])+bv(e[3])
            assert k=="atom"
            return lv(e[2])
        @lru_cache(None)
        def lv(u):
            if not u:return ""
            h,x,y,_,_,_=A.l[u]
            return bv(h) if h is not None else lv(x)+lv(y)
        for u,i in ids.items():
            ck(bv(u)==vals[i],"all_base_values")
        for i,x in enumerate(raw):
            ck(oracle(i)==x and ord_at(R,root,i)==x,"literal_position")
        stats["small_cases"]+=1
    else:
        rng=random.Random(seed)
        points={0,n-1,n//2}
        a=0
        for p in phrases:
            length=1 if p[0]=="L" else p[2]
            points.update([a,a+length-1,a+length//2])
            if a>0:points.add(a-1)
            a+=length
        points.update(rng.randrange(n) for _ in range(140))
        for i in sorted(points):
            ck(ord_at(R,root,i)==oracle(i),"huge_symbolic_position")
        stats["huge_cases"]+=1
        stats["max_huge_length_bits"]=max(stats["max_huge_length_bits"],n.bit_length())
        ck(n>10**10,"huge_not_expanded")

def enum_parses(n,prefix=(),pos=0):
    if pos==n:
        yield prefix;return
    for s in "ab":
        yield from enum_parses(n,prefix+(("L",s),),pos+1)
    for s in range(pos):
        for m in range(1,n-pos+1):
            yield from enum_parses(n,prefix+(("C",s,m),),pos+m)

def random_small(rng):
    P=[];a=0
    target=rng.randint(8,150)
    while a<target:
        if a==0 or rng.randrange(4)==0:
            P.append(("L",rng.choice("abc")));a+=1
        else:
            s=rng.randrange(a);m=rng.randint(1,min(17,target-a))
            P.append(("C",s,m));a+=m
    return P

def huge_case(seed):
    rng=random.Random(seed)
    P=[("L",s) for s in "abccab"];a=len(P)
    for j in range(55):
        # Wide varying overlaps and repeated references to non-aligned ends.
        s=rng.randrange(a)
        if j%5==0:s=a-1
        m=a+rng.randrange(max(1,a//3))
        P.append(("C",s,m));a+=m
        if j%11==8:
            P.append(("L",rng.choice("xyz")));a+=1
    return P

def main():
    for n in range(1,5):
        for p in enum_parses(n):
            run_case(p,True)
    rng=random.Random(921745)
    for _ in range(140):
        run_case(random_small(rng),True)
    # Long literal-unit and almost-equal-length symbolic chains, alternating
    # source boundary alignments and overlap across multiple merge levels.
    for k in (8,16,31,48,65):
        P=[("L","a"),("L","b")]
        a=2
        for j in range(k):
            m=(j%3)+1
            s=max(0,a-(j%5+1))
            P.append(("C",s,m));a+=m
        run_case(P,True)
    for seed in range(7):
        run_case(huge_case(seed),False,seed+170)
    print(json.dumps({"scope":"serial exact physical replay, not timing",
                      "counts":dict(sorted(stats.items()))},sort_keys=True,indent=2))
if __name__=="__main__":
    main()
