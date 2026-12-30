#!/usr/bin/env python3
"""Deterministic exact finite controls; no dependencies, search services or hardware tests."""
from collections import Counter, defaultdict
from itertools import product, combinations
from math import comb
import json, random, sys
sys.setrecursionlimit(100000)
T=Counter()
def edge(a,b):
    assert a!=b
    return (min(a,b),max(a,b))
def triangle(a,b,c): return frozenset((edge(a,b),edge(a,c),edge(b,c)))
def biclique(A,B): return frozenset(edge(a,b) for a in A for b in B)
def blocks(edges):
    g=defaultdict(list)
    for u,v in sorted(edges): g[u].append(v); g[v].append(u)
    tin={}; low={}; stack=[]; out=[]
    def dfs(u,parent):
        tin[u]=low[u]=len(tin)
        for v in g[u]:
            if v==parent: continue
            if v not in tin:
                stack.append(edge(u,v)); dfs(v,u); low[u]=min(low[u],low[v])
                if low[v]>=tin[u]:
                    stop=edge(u,v); S=set()
                    while True:
                        e=stack.pop(); S.add(e)
                        if e==stop: break
                    out.append(frozenset(S))
            elif tin[v]<tin[u]:
                stack.append(edge(u,v));low[u]=min(low[u],tin[v])
    for u in sorted(g):
        if u not in tin:
            dfs(u,None);assert not stack
    return set(out)
def iscycle(B):
    if len(B)==1:return True
    d=Counter(v for e in B for v in e)
    return len(d)==len(B) and set(d.values())=={2}
def bank(P):
    assert P>=2
    q=lambda i,j:3*i+j
    W=list(range(9,9+P)); F=list(range(9+P,9+2*P)); N=9+2*P
    B=[[],[]]
    for i in range(3):
        B[0].append(triangle(*(q(i,j) for j in range(3))))
        B[1].append(triangle(*(q(j,i) for j in range(3))))
    B[0].append(triangle(*(q(i,i) for i in range(3))))
    B[1].append(triangle(*(q(i,(i+1)%3) for i in range(3))))
    for i in range(P):
        B[0].append(triangle(0,W[i],F[i]))
        B[1].append(triangle(1,W[i],F[(i+1)%P]))
    E=[set().union(*X) for X in B]
    assert len(E[0])==len(E[1])==3*(N-1)//2 and not E[0]&E[1]
    assert all(edge(u,v) not in E[0]|E[1] for u,v in combinations(W,2))
    for k in (0,1):
        assert blocks(E[k])==set(B[k]);assert all(iscycle(x) for x in B[k])
    T['bank_physical_edges']+=len(E[0])+len(E[1]);T['bank_independent_pairs']+=comb(P,2)
    return N,W,B,E

def center_ok(labels,orient,ec):
    # orient[i] = color of first listed label. Each color on >=2 edges needs common anchor.
    for c in (0,1):
        A=[labels[i][0 if orient[i]==c else 1] for i,e in enumerate(ec) if e==c]
        if len(set(A))>1:return False
    return True

def local_controls():
    labs=[(1,3),(1,4),(2,5),(2,6)]
    for s in product(range(2),repeat=4):
        for e in product(range(2),repeat=4):
            yes=center_ok(labs,s,e)
            exp=(s[0]==s[1] and s[2]==s[3] and s[0]!=s[2] and e==s)
            assert yes==exp
            T['equality_center_actual_spoke_color_tables']+=1
    for c in range(2,7):
        n=2*c; labs=[(0,i+1) for i in range(n)]
        # Exhaustive literal edge/port tables through c=5 and sampled full literal rows c=6.
        ss=list(product(range(2),repeat=n))
        if c==6:ss=ss[::31]+[(0,)*n,(1,)*n]
        for s in ss:
            uniform=len(set(s))==1;count=0
            for e in product(range(2),repeat=n):
                yes=center_ok(labs,s,e)
                exp=(e==s or (uniform and sum(a!=b for a,b in zip(s,e))==1))
                assert yes==exp
                bounded=yes and sum(e)==c
                assert bounded==(e==s and sum(s)==c)
                count+=yes
                T['clause_actual_spoke_color_tables']+=1
            assert count==(n+1 if uniform else 1)
    # Explicit all-uniform worst-case bank of repeated centers: pick one real omitted edge
    # per center, construct physical majority-color K(ell,R0) witness with common anchor.
    for ell in range(3,8):
        c=ell-1;n=2*c
        for R0 in range(ell,ell+4):
            h=(R0-1)*comb(n,ell)
            anchor=0;ports=list(range(1,n+1));centers=list(range(n+1,n+1+h))
            for pat in range(n+2):
                E={edge(anchor,p) for p in ports};sel=defaultdict(list)
                for j,v in enumerate(centers):
                    miss=(None if pat==n else (j*(pat+1)+pat)%n)
                    avail=[p for i,p in enumerate(ports) if i!=miss]
                    E.update(edge(v,p) for p in avail)
                    key=tuple(avail[:ell]);sel[key].append(v)
                key,V=max(sel.items(),key=lambda z:len(z[1]))
                assert len(V)>=R0-1
                witness=biclique(key,[anchor]+V[:R0-1]);assert witness<=E
                T['uniform_bank_actual_witness_edges']+=len(witness)
                T['uniform_bank_actual_majority_edges']+=len(E)
            for majority in range(ell,n):
                A=ports[:majority];E=biclique([anchor]+centers,A)
                assert biclique([anchor]+centers[:R0-1],A[:ell])<=E
                T['mixed_unbalanced_actual_witness_edges']+=ell*R0
    for c in range(2,12):
        for s in product(range(2),repeat=3):
            for ref in (0,1):
                possible=[d for d in (0,1) if sum(s)+d+(c-2)*ref+(c-2)*(1-ref)==c]
                assert bool(possible)==(len(set(s))>1)
                T['padding_literal_count_checks']+=2

class Compiler:
    def __init__(self, formula, c,h):
        self.F=formula;self.c=c;self.h=h;self.L=0;self.nextlab=1;self.nextvert=0
        self.labels={};self.eq=[];self.cl=[];self.dummies=[];self.var_of={}
        m=len(formula);occ=defaultdict(list);self.term={}
        for j,C in enumerate(formula):
            for t,(v,neg) in enumerate(C): occ[v].append((j,t,neg))
            for t in range(2*(c-2)):
                occ[-1].append((j,4+t,int(t>=c-2)))
        # One equality center per literal/reference occurrence; consecutive centers share exactly one port.
        for v,os in sorted(occ.items()):
            g=[[self.lab(),self.lab()] for _ in os];groups=[[[],[]] for _ in os]
            for j in range(len(os)-1):
                p=self.port(g[j][0],g[j+1][1]);groups[j][0].append(p);groups[j+1][1].append(p)
            for j,(idx,t,neg) in enumerate(os):
                r=1-neg;p=self.port(g[j][r],0);groups[j][r].append(p);self.term[idx,t]=p
                for r2 in range(2):
                    while len(groups[j][r2])<2:groups[j][r2].append(self.port(g[j][r2],self.lab()))
                z=self.vert();self.eq.append((v,z,tuple(map(tuple,groups[j])),tuple(g[j])))
        for j in range(m):
            d=self.port(0,self.lab());self.dummies.append(d);self.term[j,3]=d
            P=tuple(self.term[j,t] for t in range(2*c));Z=tuple(self.vert() for _ in range(h));self.cl.append((j,P,Z))
        D=max(8,2*c+1);self.P=3*D+2
        neigh=[tuple(x for G in Gs for x in G) for _,_,Gs,_ in self.eq]+[P for _,P,_ in self.cl]
        conflict=defaultdict(set)
        for ports in neigh:
            S=sorted(set(a for p in ports for a in self.labels[p] if a))
            assert len(S)<=D
            for a,b in combinations(S,2): conflict[a].add(b);conflict[b].add(a)
        mp={0:0}
        for a in range(1,self.nextlab):
            assert len(conflict[a])<=3*(D-1)
            used={mp[b] for b in conflict[a] if b in mp};mp[a]=next(j for j in range(1,self.P) if j not in used)
        for ports in neigh:
            S=set(a for p in ports for a in self.labels[p]);assert len(S)==len({mp[a] for a in S})
            T['palette_literal_distinctions']+=comb(len(S),2)
        self.mp=mp;self.N,self.W,self.B,self.E=bank(self.P)
        self.a=lambda lab:self.W[self.mp[lab]]
        self.p=lambda v:self.N+v
        allE=set(self.E[0])|set(self.E[1]);size=len(allE)
        for p,(a,b) in self.labels.items():allE.update((edge(self.p(p),self.a(a)),edge(self.p(p),self.a(b))))
        assert len(allE)==size+2*len(self.labels);size=len(allE)
        for _,z,Gs,g in self.eq:
            for r in range(2):
                for p in Gs[r]:allE.add(edge(self.p(z),self.p(p)))
            A=[set(self.a(a) for a in self.labels[p]) for G in Gs for p in G]
            for i,j in combinations(range(4),2):
                assert A[i]&A[j]==({self.a(g[i//2])} if i//2==j//2 else set())
                T['actual_eq_port_label_intersections']+=1
        assert len(allE)==size+4*len(self.eq);size=len(allE)
        for _,P,Z in self.cl:
            for z in Z:
                for p in P:allE.add(edge(self.p(z),self.p(p)))
            for p,q in combinations(P,2):
                assert {self.a(a) for a in self.labels[p]}&{self.a(a) for a in self.labels[q]}=={self.a(0)}
                T['actual_clause_port_label_intersections']+=1
        assert len(allE)==size+2*c*h*len(self.cl)
        self.allE=allE;T['actual_compiled_graph_edges']+=len(allE)
        T['actual_compiled_graph_vertices']+=self.N+self.nextvert
    def vert(self):v=self.nextvert;self.nextvert+=1;return v
    def lab(self):a=self.nextlab;self.nextlab+=1;return a
    def port(self,a,b):p=self.vert();assert a!=b;self.labels[p]=(a,b);return p
    def verify(self,bits,ref):
        truth=[tuple(bits[v]^neg for v,neg in C) for C in self.F]
        good=all(len(set(s))>1 for s in truth)
        for s in truth:
            opts=[d for d in (0,1) if sum(s)+d+self.c-2==self.c]
            assert bool(opts)==(len(set(s))>1)
        if not good:
            T['rejected_full_assignments']+=1;return False
        bit={**bits,-1:ref};col={};B=[list(self.B[0]),list(self.B[1])]
        def add(e,k):
            if e in col:assert col[e]==k
            else: col[e]=k
        def spoke(p,a,k):
            assert a in self.labels[p]
            add(edge(self.p(p),self.a(a)),k)
            b=next(b for b in self.labels[p] if b!=a)
            add(edge(self.p(p),self.a(b)),1-k)
        for k in (0,1):
            for e in self.E[k]:add(e,k)
        for v,z,Gs,g in self.eq:
            for r in range(2):
                k=bit[v]^r
                for p in Gs[r]:spoke(p,g[r],k);add(edge(self.p(z),self.p(p)),k)
                B[k].append(biclique([self.a(g[r]),self.p(z)],[self.p(p) for p in Gs[r]]))
        for j,P,Z in self.cl:
            d=2-sum(truth[j]);assert d in (0,1);spoke(self.dummies[j],0,d)
            cols=[col[edge(self.p(p),self.a(0))] for p in P]
            assert cols[:3]==list(truth[j]) and cols[3]==d and sum(cols)==self.c
            for k in (0,1):
                Q=[self.p(p) for p,v in zip(P,cols) if v==k]
                for z in Z:
                    for p in Q:add(edge(self.p(z),p),k)
                B[k].append(biclique([self.a(0)]+[self.p(z) for z in Z],Q))
        assert set(col)==self.allE
        for k in (0,1):
            E={e for e,v in col.items() if v==k};U=set();occupied=set()
            for Q in B[k]:
                assert not U&Q and Q<=E;U.update(Q)
                if Q not in self.B[k]:
                    verts={v for e in Q for v in e};assert len(verts&set(self.W))==1
                    new=verts-set(self.W);assert not occupied&new;occupied.update(new)
            for e in E-U:
                assert len(set(e)&set(self.W))==1 and not (set(e)-set(self.W))&occupied
                occupied.update(set(e)-set(self.W));B[k].append(frozenset([e]))
            # Independently compute the exact biconnected edge blocks of the physical layer.
            assert blocks(E)==set(B[k]);assert sum(map(len,B[k]))==len(E)
            if self.c==2 and self.h==1:assert all(iscycle(Q) for Q in B[k])
            T['full_colored_layer_edges']+=len(E);T['exact_physical_biconnected_blocks']+=len(B[k])
        T['accepted_full_assignments']+=1;return True

def full_controls():
    rng=random.Random(632026)
    tests=[(1,[[(0,0)]*3]),(1,[[(0,0),(0,0),(0,1)]]),
           (2,[[(0,0),(1,1),(0,0)],[(1,0),(0,1),(1,0)]]),
           (3,[[(0,0),(1,0),(2,0)],[(0,1),(1,1),(2,1)]])]
    for i in range(96):
        n=1+i%4;m=1+(i//4)%4
        tests.append((n,[[(rng.randrange(n),rng.randrange(2)) for _ in range(3)] for j in range(m)]))
    for i,(n,F) in enumerate(tests):
        c,h=[(2,1),(3,1),(2,8),(3,45)][i%4]
        C=Compiler(F,c,h);T['full_formula_instances']+=1
        sat=False
        for b in product(range(2),repeat=n):
            bits=dict(enumerate(b));expected=all(len({bits[v]^neg for v,neg in Q})==2 for Q in F)
            for ref in (0,1):
                assert C.verify(bits,ref)==expected; sat|=expected
        T['satisfiable_instances' if sat else 'unsatisfiable_instances']+=1

def main():
    for p in range(2,37):bank(p)
    local_controls();full_controls()
    print(json.dumps({'controls':dict(sorted(T.items())), 'total_counted_controls':sum(T.values()), 'status':'EXACT_PASS'},indent=2,sort_keys=True))
if __name__=='__main__':main()
