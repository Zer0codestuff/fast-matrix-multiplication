#!/usr/bin/env python3
"""Exact physical compressed BMS conversion, with independent small/large oracles."""
from collections import Counter
import json
import random

class List:
    __slots__ = ('id','left','right','leaf','height','count','length','largest')
    def __init__(self,id,left,right,leaf):
        self.id=id; self.left=left; self.right=right; self.leaf=leaf
        if leaf is not None:
            self.height=0; self.count=1; self.length=leaf.length; self.largest=leaf
        else:
            assert left and right and abs(left.height-right.height)<=1
            self.height=1+max(left.height,right.height)
            self.count=left.count+right.count; self.length=left.length+right.length
            self.largest=left.largest if left.largest.length>=right.largest.length else right.largest

def height(v): return -1 if v is None else v.height
def size(v): return 0 if v is None else v.count
def length(v): return 0 if v is None else v.length

class Base:
    __slots__=('id','length','active','letter','leaf','children','heavy','side','left','right','par','sz','agg','label')
    def __init__(self,id,n,active=False,letter=None):
        self.id=id; self.length=n; self.active=active; self.letter=letter
        self.leaf=None; self.children=None; self.heavy=None; self.side=(None,None)
        self.left=None; self.right=None; self.par=None; self.sz=1
        self.agg=(None,None); self.label=(None,None)

def auxsize(v): return 0 if v is None else v.sz

class Machine:
    def __init__(self,n,counts):
        self.n=n; self.C=counts; self.bases=[]; self.lists=0; self.live={}
        self.start=self.base(n,True)
    def lst(self,a=None,b=None,leaf=None):
        self.lists+=1
        x=List(self.lists,a,b,leaf)
        assert 1<=x.count<=x.length<=self.n
        self.C['actual_avl_nodes']+=1
        self.C['max_avl_height']=max(self.C['max_avl_height'],x.height)
        return x
    def base(self,n,active=False,letter=None):
        assert 1<=n<=self.n
        x=Base(len(self.bases),n,active,letter)
        self.bases.append(x); x.leaf=self.lst(leaf=x)
        if active: self.live[x.id]=x
        self.C['actual_base_handles']+=1
        return x
    def balance(self,a,b):
        assert a and b
        if height(a)>height(b)+1:
            al,ar=a.left,a.right
            if height(al)>=height(ar):
                return self.lst(al,self.lst(ar,b))
            return self.lst(self.lst(al,ar.left),self.lst(ar.right,b))
        if height(b)>height(a)+1:
            bl,br=b.left,b.right
            if height(br)>=height(bl):
                return self.lst(self.lst(a,bl),br)
            return self.lst(self.lst(a,bl.left),self.lst(bl.right,br))
        return self.lst(a,b)
    def join(self,a,b):
        if not a: return b
        if not b: return a
        if a.height>b.height+1:
            return self.balance(a.left,self.join(a.right,b))
        if b.height>a.height+1:
            return self.balance(self.join(a,b.left),b.right)
        return self.lst(a,b)
    def join3(self,a,b,c): return self.join(self.join(a,b),c)
    def split_index(self,a,k):
        assert 0<=k<=size(a)
        if k==0: return None,a
        if k==size(a): return a,None
        assert a.leaf is None
        if k<=size(a.left):
            u,v=self.split_index(a.left,k); return u,self.join(v,a.right)
        u,v=self.split_index(a.right,k-size(a.left)); return self.join(a.left,u),v
    def select(self,a,t,by_max=False):
        """Return full preceding list, selected base, local coordinate, following list."""
        assert a and (by_max or 0<=t<a.length)
        l=r=None
        while a.leaf is None:
            if (a.left.largest.length>=a.right.largest.length if by_max else t<a.left.length):
                r=self.join(a.right,r); a=a.left
            else:
                if not by_max: t-=a.left.length
                l=self.join(l,a.left); a=a.right
        return l,a.leaf,t,r
    def build(self,children):
        if not children: return None
        if len(children)==1: return children[0].leaf
        m=len(children)//2
        return self.lst(self.build(children[:m]),self.build(children[m:]))

    @staticmethod
    def auxroot(x):
        return x.par is None or (x.par.left is not x and x.par.right is not x)
    def prod(self,a,b):
        return self.join(a[0],b[0]),self.join(b[1],a[1])
    def pull(self,x):
        x.sz=1+auxsize(x.left)+auxsize(x.right)
        a=x.right.agg if x.right else (None,None)
        b=x.left.agg if x.left else (None,None)
        x.agg=self.prod(self.prod(a,x.label),b)
        self.C['actual_path_aggregate_pulls']+=1
    def rotate(self,x):
        p=x.par; g=p.par
        if not self.auxroot(p):
            if g.left is p: g.left=x
            else: assert g.right is p; g.right=x
        x.par=g
        if p.left is x:
            p.left=x.right
            if p.left: p.left.par=p
            x.right=p
        else:
            assert p.right is x
            p.right=x.left
            if p.right: p.right.par=p
            x.left=p
        p.par=x
        self.pull(p); self.pull(x); self.C['actual_splay_rotations']+=1
    def splay(self,x):
        while not self.auxroot(x):
            p=x.par
            if not self.auxroot(p):
                g=p.par
                if (g.left is p)==(p.left is x): self.rotate(p)
                else: self.rotate(x)
            self.rotate(x)
    def access(self,x):
        last=None; y=x
        while y is not None:
            self.splay(y)
            old=y.par
            y.right=last
            if last: last.par=y
            self.pull(y); last=y; y=old
        self.splay(x)
        assert x.right is None
        self.C['actual_accesses']+=1
    def bind(self,x,children):
        assert x.children is None and x.heavy is None and children.length==x.length
        self.access(x); assert x.left is None and x.par is None
        l,h,_,r=self.select(children,0,True)
        assert h is not x and length(l)+h.length+length(r)==x.length
        assert not l or 2*l.largest.length<=x.length
        assert not r or 2*r.largest.length<=x.length
        self.C['physical_heavy_edge_and_side_bounds']+=1
        x.children=children; x.heavy=h; x.side=(l,r); x.label=(l,r)
        if x.active: del self.live[x.id]; x.active=False
        self.pull(x); x.par=h
        self.C['actual_links']+=1
    def macro(self,a):
        assert a
        if a.leaf is not None: return a.leaf
        x=self.base(a.length); self.bind(x,a); return x
    def repeat(self,a,k):
        assert k>=1
        if k==1:return a
        cur=self.macro(a); out=None
        while k:
            if k&1: out=self.join(out,cur.leaf)
            k//=2
            if k: cur=self.macro(self.join(cur.leaf,cur.leaf))
        return out
    def depth(self,x):
        self.access(x); return x.sz-1
    def prefix(self,x,k):
        """Actual root-path rank selection and ordered aggregate of last k vertices."""
        if k==0:return x,None,None
        self.access(x); assert 0<k<x.sz
        j=x.sz-1-k; u=x
        while True:
            s=auxsize(u.left)
            if j<s: u=u.left
            elif j==s: break
            else: j-=s+1; u=u.right
        self.splay(u)
        assert auxsize(u.right)==k
        l,r=u.right.agg
        assert length(l)+u.length+length(r)==x.length
        self.C['actual_path_prefix_length_checks']+=1
        return u,l,r
    def run(self,v,t,cut):
        assert 0<=t<=v.length if cut else 0<=t<v.length
        lo=0; hi=self.depth(v)
        while lo<hi:
            mid=(lo+hi+1)//2
            u,l,r=self.prefix(v,mid)
            ok=length(l)<=t and (t<=v.length-length(r) if cut else t<v.length-length(r))
            if ok: lo=mid
            else: hi=mid-1
        return self.prefix(v,lo)
    def find(self,v,t):
        while True:
            u,l,r=self.run(v,t,False)
            t-=length(l); v=u
            if v.heavy is None:
                assert v.active or v.letter is not None
                assert 0<=t<v.length
                return v,t
            a,b=v.side
            if t<length(a):
                _,v,t,_=self.select(a,t)
            else:
                assert t>=length(a)+v.heavy.length
                t-=length(a)+v.heavy.length
                _,v,t,_=self.select(b,t)
            self.C['actual_access_light_descents']+=1
    def delim(self,t):
        if t==self.n: return t
        _,off=self.find(self.start,t); return t-off
    def splitat(self,t):
        if t==self.n or t==0: return
        v,off=self.find(self.start,t)
        assert v.active
        if off:
            a=self.base(off,True); b=self.base(v.length-off,True)
            self.bind(v,self.join(a.leaf,b.leaf))
            self.C['actual_active_splits']+=1
    def cut(self,v,t):
        l=r=None; total=v.length; original=t
        while 0<t<v.length:
            u,a,b=self.run(v,t,True)
            l=self.join(l,a); r=self.join(b,r)
            t-=length(a); v=u
            if not 0<t<v.length: break
            assert v.heavy is not None, ('partial active',v.id,t)
            a,b=v.side; h=v.heavy
            if t<length(a):
                p,v,t,s=self.select(a,t)
                l=self.join(l,p); r=self.join3(s,self.join(h.leaf,b),r)
            else:
                assert t>length(a)+h.length
                p,v,t,s=self.select(b,t-length(a)-h.length)
                l=self.join3(l,self.join(a,h.leaf),p); r=self.join(s,r)
            self.C['actual_cut_light_descents']+=1
        if t==0: r=self.join(v.leaf,r)
        else:
            assert t==v.length; l=self.join(l,v.leaf)
        assert length(l)==original and length(r)==total-original
        self.C['actual_cut_length_checks']+=1
        return l,r
    def cutlist(self,a,t):
        if t==0:return None,a
        if t==length(a):return a,None
        p,v,off,s=self.select(a,t)
        l,r=self.cut(v,off)
        return self.join(p,l),self.join(r,s)
    def extract(self,l,r):
        assert 0<=l<r<=self.n
        prefix,_=self.cut(self.start,r)
        _,mid=self.cutlist(prefix,l)
        assert length(mid)==r-l
        self.C['actual_source_extractions']+=1
        return mid
    def physical_tokens(self,v=None):
        """Only for small independent checks; not used by compressed conversion."""
        if v is None:v=self.start
        if v.active:return [(v.id,i) for i in range(v.length)]
        if v.letter is not None:return [v.letter]
        def rec(a):
            if a.leaf:return self.physical_tokens(a.leaf)
            return rec(a.left)+rec(a.right)
        return rec(v.children)
    def check_path(self,v,k):
        """Independent sequential represented-heavy walk, only in verifier."""
        a=[];b=[];u=v
        def ids(x):
            if not x:return []
            if x.leaf:return [x.leaf.id]
            return ids(x.left)+ids(x.right)
        for _ in range(k):
            assert u.heavy
            a+=ids(u.side[0]); b=ids(u.side[1])+b; u=u.heavy
        v2,l,r=self.prefix(v,k)
        assert u is v2 and a==ids(l) and b==ids(r)
        self.C['independent_literal_path_word_checks']+=1
    def label(self,literals):
        bank={}
        for p,a in literals:
            x,i=self.find(self.start,p)
            assert x.active
            bank.setdefault(x.id,[]).append((i,a))
        assert set(bank)==set(self.live)
        for bid,records in sorted(bank.items()):
            v=self.live[bid]
            records.sort()
            assert [i for i,a in records]==list(range(v.length))
            literals2=[self.base(1,False,a) for i,a in records]
            self.bind(v,self.build(literals2))
            self.C['literal_offsets_bound']+=len(records)
        assert not self.live
    def emit(self):
        rules=[];lens=[];depths=[];mapped={};ident={};term={}
        def terminal(a):
            if a not in term:
                term[a]=len(rules);rules.append((a,));lens.append(1);depths.append(0)
            return term[a]
        def emit_list(l):
            if l.leaf:return mapped[l.leaf.id]
            if l.id not in ident:
                x,y=emit_list(l.left),emit_list(l.right)
                ident[l.id]=len(rules);rules.append((x,y));lens.append(lens[x]+lens[y])
                depths.append(1+max(depths[x],depths[y]))
                assert lens[-1]==l.length
                self.C['actual_emitted_binary_rules']+=1
            return ident[l.id]
        for v in sorted(self.bases,key=lambda v:(v.length,v.id)):
            u,a,b=self.prefix(v,self.depth(v))
            assert u.letter is not None and u.length==1
            if v.length==1:
                assert not a and not b
                mapped[v.id]=terminal(u.letter)
            else:
                assert not a or 2*a.largest.length<=v.length
                assert not b or 2*b.largest.length<=v.length
                # The root can have a greater ID but its literal symbol is already allocated
                # because all length-one bases are processed before v.
                assert mapped[u.id]==terminal(u.letter)
                mapped[v.id]=emit_list(self.join3(a,u.leaf,b))
            assert lens[mapped[v.id]]==v.length
            self.C['actual_final_base_rewrites']+=1
        start=mapped[self.start.id]
        assert lens[start]==self.n
        self.C['max_emitted_depth']=max(self.C['max_emitted_depth'],depths[start])
        assert depths[start]<=4*(self.n.bit_length()+1)**2
        return rules,lens,start,mapped
    def process(self,phrases,small=False,order=None):
        n=self.n; at=0; eq=[]; literals=[]
        for m,s,a in phrases:
            assert m>=1 and at+m<=n
            if s is None:
                assert m==1 and a is not None; literals.append((at,a))
            else:
                assert 0<=s<=n-m; eq.append((at,s,m))
            at+=m
        assert at==n
        if order is not None: eq=[eq[i] for i in order]
        parents=list(range(n)) if small else None
        def root(p):
            while parents[p]!=p:
                parents[p]=parents[parents[p]];p=parents[p]
            return p
        def check_partition():
            actual=self.physical_tokens()
            u={};v={}
            for i,a in enumerate(actual):
                b=root(i)
                assert a not in u or u[a]==b
                assert b not in v or v[b]==a
                u[a]=b;v[b]=a
            self.C['actual_partition_position_checks']+=n
            assert len(u)==sum(x.length for x in self.live.values())
        if small: check_partition()
        for x,y,m in eq:
            for t in (x,x+m,y,y+m):self.splitat(t)
            c=0
            while c<m:
                p=x+c;q=y+c
                X,i=self.find(self.start,p);Y,j=self.find(self.start,q)
                assert i==j==0 and X.active and Y.active
                if X is Y:
                    if small: assert root(p)==root(q)
                    self.C['actual_cycle_rejections']+=1
                    return None
                if Y.length>X.length: X,Y=Y,X;p,q=q,p;x,y=y,x
                ell=X.length
                r=self.delim(q+ell)-q
                Yp,_=self.find(self.start,q+ell-1)
                assert 1<=Y.length<=r<=ell<=m-c
                e=ell//r if r<ell and Yp is X else 1
                d=e*r
                if e>1:self.C['actual_periodic_blocks']+=1
                self.splitat(p+d); A,off=self.find(self.start,p)
                assert A.active and off==0 and A.length==d
                source=self.extract(q,q+r)
                if small:
                    def collect(l):
                        if l.leaf:return self.physical_tokens(l.leaf)
                        return collect(l.left)+collect(l.right)
                    tok=collect(source)
                    assert all(a[0]!=A.id for a in tok)
                    self.C['actual_source_exclusion_position_checks']+=r
                    for j in range(d):
                        f,g=root(p+j),root(q+j)
                        assert f!=g
                        parents[f]=g
                    self.C['individual_accepted_edge_checks']+=d
                self.bind(A,self.repeat(source,e));c+=d
                self.C['actual_cursor_blocks']+=1
                if small:
                    check_partition()
                    v=self.bases[(len(self.bases)*29+c)%len(self.bases)]
                    self.check_path(v,(c+v.id)%(self.depth(v)+1))
        if small:check_partition()
        self.label(literals)
        return self.emit()

def oracle(phrases):
    f=[];literal={}
    for m,s,a in phrases:
        if s is None:
            literal[len(f)]=a;f.append(-1)
        else:f.extend(range(s,s+m))
    result=[]
    for i in range(len(f)):
        seen=set();p=i
        while f[p]!=-1:
            if p in seen:return None
            seen.add(p);p=f[p]
        result.append(literal[p])
    return result

def compressed_edges(f,labels):
    out=[];p=0;n=len(f)
    while p<n:
        if f[p] is None:out.append((1,None,labels[p]));p+=1;continue
        s=f[p];m=1
        while p+m<n and f[p+m] is not None and f[p+m]==s+m:m+=1
        out.append((m,s,None));p+=m
    return out

def value(grammar,p,symbol=None):
    rules,lens,start,_=grammar
    i=start if symbol is None else symbol
    assert 0<=p<lens[i]
    while len(rules[i])==2:
        a,b=rules[i]
        if p<lens[a]:i=a
        else:p-=lens[a];i=b
    return rules[i][0]

def smallcheck(phrases,C,rng,shuffle=True):
    N=sum(m for m,s,a in phrases);expected=oracle(phrases)
    ids=list(range(sum(s is not None for m,s,a in phrases)))
    if shuffle:rng.shuffle(ids)
    m=Machine(N,C);g=m.process(phrases,True,ids)
    C['small_descriptions']+=1
    assert (g is None)==(expected is None)
    if g is not None:
        C['small_valid_descriptions']+=1
        assert [value(g,i) for i in range(N)]==expected
        C['actual_small_grammar_position_checks']+=N
        for base in m.bases:
            literal=m.physical_tokens(base)
            sym=g[3][base.id]
            assert [value(g,i,sym) for i in range(base.length)]==literal
            C['actual_all_base_position_checks']+=base.length
    else:C['small_invalid_descriptions']+=1

def reversed_scheme(phr):
    n=sum(m for m,s,a in phr)
    return [(m,None if s is None else n-s-m,a) for m,s,a in reversed(phr)]

def shifted(phr,delta):
    return [(m,None if s is None else s+delta,a) for m,s,a in phr]

def main():
    C=Counter();rng=random.Random(926402)
    # Exhaustive tiny functional graphs, all directions, duplicates and self loops.
    import itertools
    for n in range(1,5):
        for f0 in itertools.product(range(-1,n),repeat=n):
            f=[None if x==-1 else x for x in f0]
            labels=[chr(97+i%3) for i in range(n)]
            smallcheck(compressed_edges(f,labels),C,rng)
    # Random rooted forests in arbitrary topological position permutations.
    for _ in range(185):
        n=rng.randint(10,65);p=list(range(n));rng.shuffle(p);f=[None]*n
        for i in range(1,n):
            if rng.randrange(5):f[p[i]]=rng.choice(p[:i])
        smallcheck(compressed_edges(f,[chr(97+rng.randrange(4)) for i in range(n)]),C,rng)
    # Long copy intervals including overlapping periods, then reverse/mix direction.
    for _ in range(95):
        seed=rng.randint(1,7)
        phr=[(1,None,chr(97+rng.randrange(4))) for _ in range(seed)]
        at=seed
        for _ in range(rng.randint(2,7)):
            m=rng.randint(1,12);s=rng.randrange(at)
            phr.append((m,s,None));at+=m
        smallcheck(phr,C,rng)
        smallcheck(reversed_scheme(phr),C,rng)
        if at<=55:smallcheck(phr+shifted(reversed_scheme(phr),at),C,rng)
    # Reorder positions by permuting blocks of an acyclic one-sided map.
    # Split into maximal translated intervals afresh, preserving true forward and backward edges.
    for _ in range(150):
        n=rng.randint(12,75);f=[None]*n
        at=3
        while at<n:
            m=min(n-at,rng.randint(1,13));s=rng.randrange(at)
            for i in range(m):f[at+i]=s+i
            at+=m
        blocks=[];at=0
        while at<n:
            m=min(n-at,rng.randint(1,12));blocks.append(list(range(at,at+m)));at+=m
        rng.shuffle(blocks);perm=sum(blocks,[]);inverse={p:i for i,p in enumerate(perm)}
        f2=[None if f[p] is None else inverse[f[p]] for p in perm]
        smallcheck(compressed_edges(f2,[chr(97+p%3) for p in perm]),C,rng)
    # Huge valid descriptions with independent periodic formulas. A forward and backward
    # block are joined in one scheme; phrases processed in random order.
    for power in (24,35,47,59):
        for period in (1,3,7):
            N=(1<<power)+period+19
            alphabet='abcdefg'[:period]
            base=[(1,None,a) for a in alphabet]+[(N-period,0,None)]
            ph=base+shifted(reversed_scheme(base),N)
            count=sum(s is not None for m,s,a in ph);order=list(range(count));rng.shuffle(order)
            M=Machine(2*N,C);g=M.process(ph,False,order)
            assert g is not None
            for i in [0,1,N-2,N-1,N,N+1,2*N-2,2*N-1]+[rng.randrange(2*N) for _ in range(180)]:
                exp=alphabet[(i if i<N else 2*N-1-i)%period]
                assert value(g,i)==exp
                C['independent_huge_symbolic_positions']+=1
            C['huge_valid_descriptions']+=1
        # A huge cyclic copy graph, both shifts +/-1; no raw positions allocated.
        N=(1<<power)+13
        for ph in ([(N-1,1,None),(1,0,None)],[(1,N-1,None),(N-1,0,None)]):
            M=Machine(N,C);assert M.process(ph) is None
            C['huge_invalid_descriptions']+=1
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
if __name__=='__main__':main()
