#!/usr/bin/env python3
"""Exact relational isomorphism by color refinement and partial mask restriction."""
from seed_removal_types import *

def profile(D,n):
    V=[[] for i in range(n+3)]
    def edge(i,j):
        V[i].append(j);V[j].append(i)
    for m,R in enumerate(D):
        for r in R:
            if not r:continue
            j=len(V);V.append([]);edge(n+m,j)
            for i in bits(r):edge(i,j)
    c=[0]*n+[1]*3+[2]*(len(V)-n-3)
    timeline=[]
    while True:
        t=[(c[i],tuple(sorted(c[j] for j in v))) for i,v in enumerate(V)]
        d={t:i for i,t in enumerate(sorted(set(t)))}
        q=[d[v] for v in t];timeline.append(tuple(sorted(Counter(t).items())))
        if len(set(q))==len(set(c)):break
        c=q
    E=defaultdict(list)
    for i,c in enumerate(q[:n]):E[c].append(i)
    return tuple(timeline),tuple(tuple(E[c]) for c in sorted(E))
def relation_iso(S,T,n,PS=None,PT=None):
    if PS is None:PS=profile(S,n)
    if PT is None:PT=profile(T,n)
    if PS[0]!=PT[0]:return
    CS,CT=PS[1],PT[1]
    order=sum(CS,());groups={v:i for i,c in enumerate(CS) for v in c}
    def partial(A,L):
        return tuple(sorted(tuple(sorted(sum(((r>>j)&1)<<i for i,j in enumerate(L)) for r in a)) for a in A))
    natural=sum(CT,())
    if partial(S,order)==partial(T,natural):
        p=[0]*n
        for i,j in enumerate(order):p[j]=natural[i]
        return tuple(p)
    if all(len(c)==1 for c in CS):return
    target=[partial(S,order[:j+1]) for j in range(n)]
    rem=[set(c) for c in CT];W=[]
    def visit(k):
        if k==n:
            p=[0]*n
            for i,j in enumerate(order):p[j]=W[i]
            return tuple(p)
        t=groups[order[k]]
        for j in sorted(rem[t]):
            W.append(j)
            if partial(T,W)==target[k]:
                rem[t].remove(j)
                a=visit(k+1)
                if a is not None:return a
                rem[t].add(j)
            W.pop()
        return
    return visit(0)

def main(n,exclude=None,tag="",source=None,seed_source=None):
    f=H/seed_source if seed_source else H.parent.parent/'rank48-public/full_binary_rank49_population_flips.in'
    F=f.read_text().splitlines();assert int(F[0])==49
    S=[tuple(map(int,l.split())) for l in F[1:50]];assert len(S)==49 and all(len(t)==3 for t in S)
    F1=H/(source or f'pair49_deep_removals_0_n{n}.txt')
    with F1.open() as f:J=[int(l.split()[0]) for l in f if l.endswith(chr(10)) and len(l.split())==4]
    if exclude:
        E={x[0] for x in json.loads((H/exclude).read_text())['closed']}
        assert E<=set(J);J=[x for x in J if x not in E]
    total=len(J);orbit={}
    auto=H/'strassen_nested_7_automorphisms.json'
    if seed_source=='strassen_nested_seed49_5081_7.in' and auto.exists():
        A=json.loads(auto.read_text());gg=[]
        for g in A['generators']:
            p=g['terms'];D=g['modes'];U=g['maps'];assert sorted(p)==list(range(49))
            gg.append([1<<j for j in p])
            for i,t in enumerate(S):
                for m,v in enumerate(t):
                    w=0
                    while v:
                        j=(v&-v).bit_length()-1;v&=v-1;w^=U[m][j]
                    assert w==S[p[i]][D[m]]
        allm=set(J);todo=set(J);assert len(todo)==len(J)
        for k in J:
            if k not in todo:continue
            todo.remove(k);Q=[k]
            for j in Q:
                I=list(bits(j))
                for g in gg:
                    z=sum(g[i] for i in I)
                    assert z in allm
                    if z in todo:todo.remove(z);Q.append(z)
            assert A['order']%len(Q)==0
            orbit[k]=Q
        assert not todo and sum(map(len,orbit.values()))==total
        J=list(orbit)
        print('certified removal symmetry',A['order'],total,'orbits',len(J),flush=True)
    G=defaultdict(list);N=[];raw={};t0=time.monotonic();ct=Counter()
    for j,k in enumerate(J):
        I=list(bits(k))
        R=tuple(sorted(span_basis(S[i][m] for i in I) for m in range(3)))
        if R in raw:
            N[raw[R]][2]['masks'].extend(orbit.get(k,[k]));ct['raw_exact']+=1
            if j%100==99:print(j+1,len(N),dict(ct),'elapsed',round(time.monotonic()-t0,1),flush=True)
            continue
        Q=profile(R,n)
        for ii in G[Q[0]]:
            rt,c,d=N[ii]
            p=relation_iso(rt,R,n,c,Q)
            ct['comparison']+=1
            if p is not None:
                d['masks'].extend(orbit.get(k,[k]));raw[R]=ii;break
        else:
            G[Q[0]].append(len(N));raw[R]=len(N)
            N.append((R,Q,{'relations':R,'terms':coord(R,n),'masks':orbit.get(k,[k]),
                'rank_type':[n-(len(x).bit_length()-1) for x in R]}))
        if j%100==99:print(j+1,len(N),dict(ct),'elapsed',round(time.monotonic()-t0,1),flush=True)
    dst=H/f'pair49_deep_removals_classified_n{n}{tag}.json';tmp=dst.with_suffix('.tmp')
    tmp.write_text(json.dumps([x[2] for x in N],separators=(',',':'))+chr(10));tmp.replace(dst)
    print(total,'types',len(N),dict(ct),'elapsed',round(time.monotonic()-t0,1),flush=True)
if __name__=='__main__':
 import argparse
 a=argparse.ArgumentParser();a.add_argument('n',type=int);a.add_argument('--exclude');a.add_argument('--tag',default='');a.add_argument('--source');a.add_argument('--seed-source');p=a.parse_args();main(p.n,p.exclude,p.tag,p.source,p.seed_source)
