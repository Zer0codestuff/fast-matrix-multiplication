#!/usr/bin/env python3
import json, random
from collections import defaultdict, Counter
from itertools import product

counts=Counter()
INF=10**30

def choose(u,v,a,b,tie):
    if a<b or (a==b and tie=='min' and u>v): return v,u
    return u,v

def reference(n,ops,rank,tie):
    p=list(range(n)); meta=[int(not rank)]*n; L=[-1]*n; tau=[INF]*n
    records=[]; changes=[]; calls=[]; links=[]; state=[]
    def find(x,t):
        path=[x]; u=x
        while p[u]!=u:
            u=p[u]; path.append(u)
            assert len(path)<=n
        for v in path[:-1]:
            record=(t,v,p[v],u); records.append(record)
            if p[v]!=u: changes.append(record)
            p[v]=u
        calls.append((t,x,u,tuple(path)))
        state.append((t,tuple(p),tuple(meta)))
        return u
    for i,(a,b) in enumerate(ops):
        u=find(a,3*i)
        if b==-1: continue
        v=find(b,3*i+1)
        if u!=v:
            u,v=choose(u,v,meta[u],meta[v],tie)
            old=meta[u]; p[v]=u; L[v]=u; tau[v]=3*i+2
            if rank: meta[u]+=int(meta[u]==meta[v])
            else: meta[u]+=meta[v]
            links.append((3*i+2,u,v,old,meta[u]))
        state.append((3*i+2,tuple(p),tuple(meta)))
    return p,meta,L,tau,records,changes,calls,links,state

def metadata(n,ops,rank,tie):
    # Build the merge tree with explicit disjoint membership, no reference DSU pointers.
    comp=list(range(n)); tree=[dict(leaves=(i,),size=1,rank=0,winner=i) for i in range(n)]
    for i,(a,b) in enumerate(ops):
        if b==-1 or comp[a]==comp[b]: continue
        x,y=comp[a],comp[b]; A,B=tree[x],tree[y]
        node=dict(a=x,b=y,t=3*i+2,leaves=A['leaves']+B['leaves'],size=A['size']+B['size'],rank=max(A['rank'],B['rank'])+int(A['rank']==B['rank']))
        idx=len(tree); tree.append(node)
        for v in node['leaves']: comp[v]=idx
    L=[-1]*n; tau=[INF]*n; meta=[int(not rank)]*n; links=[]; dim='rank' if rank else 'size'
    for node in tree[n:]:
        A,B=tree[node['a']],tree[node['b']]
        u,v=choose(A['winner'],B['winner'],A[dim],B[dim],tie)
        assert L[v]==-1 and tau[v]==INF and meta[u]==(A[dim] if u==A['winner'] else B[dim])
        old=meta[u]; L[v]=u; tau[v]=node['t']; node['winner']=u; meta[u]=node[dim]
        links.append((node['t'],u,v,old,meta[u])); counts['merge_metadata']+=1
    depth=[]
    for v in range(n):
        u=v; d=0
        while L[u]>=0:
            assert tau[u]<tau[L[u]]
            u=L[u]; d+=1; counts['strict_loss_edges']+=1
        assert d<=n.bit_length()-1
        depth.append(d)
    H=max(depth); J=[L]
    while (1<<len(J))<=H: J.append([(-1 if u<0 else J[-1][u]) for u in J[-1]])
    def root(v,t):
        if tau[v]>t: return v
        u=v
        for A in reversed(J):
            z=A[u]
            if z>=0 and tau[z]<t: u=z
        assert L[u]>=0 and tau[L[u]]>t
        return L[u]
    direct=[]
    for i,(a,b) in enumerate(ops):
        direct.append((3*i,a,root(a,3*i)))
        if b>=0: direct.append((3*i+1,b,root(b,3*i+1)))
    return L,tau,meta,links,depth,direct

def bucket(rows,key,H):
    # Exact ordinary block histogram+prefix/scatter reference, no sort.
    if not rows:return [[] for _ in range(H+1)]
    blocks=[rows[i:i+H+1] for i in range(0,len(rows),H+1)]
    positions=[]; hist=[]
    for block in blocks:
        h=[0]*(H+1); pp=[]
        for row in block:
            k=key(row); assert 0<=k<=H
            pp.append(h[k]); h[k]+=1
        hist.append(h); positions.append(pp)
    sums=[sum(h[k] for h in hist) for k in range(H+1)]
    out=[[None]*sz for sz in sums]; prefix=[0]*(H+1)
    for block,pp,h in zip(blocks,positions,hist):
        for row,pos in zip(block,pp):
            k=key(row); j=prefix[k]+pos; assert out[k][j] is None
            out[k][j]=row; counts['bucket_scatter']+=1
        prefix=[x+y for x,y in zip(prefix,h)]
    assert prefix==sums and all(None not in q for q in out)
    return out

def compile_trace(n,L,tau,depth,direct):
    H=max(depth); bank=bucket([r for r in direct if r[1]!=r[2]],lambda r:depth[r[1]],H)
    prev=L.copy(); records=[]; changes=[]
    for d in range(H,-1,-1):
        cells={}; rows=bank[d]; seen=set()
        for t,v,R in rows:
            assert depth[v]==d and tau[v]<t and (t,v) not in seen; seen.add((t,v))
            cells[v,depth[R]]=INF; counts['common_init']+=1
        for t,v,R in rows:
            key=v,depth[R]; cells[key]=min(cells[key],t); counts['min_writes']+=1
        reps=[]
        for t,v,R in rows:
            if t==cells[v,depth[R]]: reps.append((t,v,R))
            else: records.append((t,v,R,R)); counts['redundant_nonfirst']+=1
        for rdepth,group in reversed(list(enumerate(bucket(reps,lambda r:depth[r[2]],H)))):
            assert len({v for _,v,_ in group})==len(group)
            emit=[]
            for t,v,R in group:
                w=prev[v]; assert w>=0 and (depth[w]>=rdepth) and depth[w]<d
                record=(t,v,w,R); records.append(record); counts['first_representatives']+=1
                if w!=R:
                    assert depth[w]>rdepth and tau[w]<t
                    changes.append(record); emit.append((t,w,R)); prev[v]=R
                    counts['genuine_upward_messages']+=1
            for dest,part in enumerate(bucket(emit,lambda r:depth[r[1]],H)):
                if part:
                    assert dest<d; bank[dest].extend(part)
    return [v if w<0 else w for v,w in enumerate(prev)],records,changes

def check(n,ops,rank,tie):
    p0,m0,L0,t0,ev0,ch0,call0,link0,state0=reference(n,ops,rank,tie)
    L,tau,meta,links,d,direct=metadata(n,ops,rank,tie)
    assert (L,tau,meta,links)==(L0,t0,m0,link0)
    assert direct==[r[:3] for r in call0]; counts['root_answers']+=len(direct)
    p,events,changes=compile_trace(n,L,tau,d,direct)
    assert p==p0 and sorted(events)==sorted(ev0) and sorted(changes)==sorted(ch0)
    counts['literal_visit_rows']+=len(events); counts['actual_genuine_changes']+=len(changes)
    # Decode literal direct address (t,d(v)) and physical old pointer; compare every state.
    slots={}; records=defaultdict(list)
    for row in events:
        t,v,w,R=row; key=t,d[v]; assert key not in slots; slots[key]=row; records[t].append(row)
    p=list(range(n)); meta=[int(not rank)]*n; calls=iter(call0); states=iter(state0)
    linkmap={r[0]:r for r in links}
    for i,(a,b) in enumerate(ops):
        for t in (3*i,) if b<0 else (3*i,3*i+1):
            tt,v,R,path=next(calls); assert t==tt; q=v; path2=[q]
            assert p[R]==R
            while q!=R:
                row=slots[t,d[q]]; assert row[1]==q and row[2]==p[q] and row[3]==R
                q=row[2]; path2.append(q); assert len(path2)<=n
                counts['physical_successors']+=1
            assert tuple(path2)==path and len(path2)-1==len(records[t])
            for row in records[t]: p[row[1]]=row[3]
            assert next(states)==(t,tuple(p),tuple(meta)); counts['all_state_replays']+=1
        if b>=0:
            t=3*i+2
            if t in linkmap:
                _,u,v,a0,a1=linkmap[t]; assert p[u]==u and p[v]==v and meta[u]==a0
                p[v]=u; meta[u]=a1; counts['physical_link_replays']+=1
            assert next(states)==(t,tuple(p),tuple(meta)); counts['all_state_replays']+=1
    assert p==p0 and meta==m0 and next(calls,None) is None and next(states,None) is None
    counts['tapes']+=1

def f_apply(f,r):
    return r if f is None else max(r,f[0]+int(r>=f[1]))

def comp(g,f):
    if f is None:return g
    if g is None:return f
    M,t=f; N,u=g
    if N<M:return f
    if N==M:return M,0
    return N,0 if u<=M else t if u==M+1 else u

functions=[None]+[(M,t) for M in range(20) for t in range(M+1)]
for f,g in product(functions,repeat=2):
    h=comp(g,f)
    for r in range(24):
        assert f_apply(h,r)==f_apply(g,f_apply(f,r)); counts['rank_map_composition']+=1
for s in range(30):
    for r in range(40):
        assert f_apply((s,s),r)==max(r,s)+int(r==s); counts['rank_map_base']+=1

# All length <=4 tapes on n=2; every combination of Find and ordered Union.
small=[(a,b) for a in range(2) for b in (-1,0,1)]
for m in range(5):
    for ops in product(small,repeat=m):
        for rank,tie in product((False,True),('min','first')):check(2,ops,rank,tie)
# Actual balanced forests, maximal depth; reversed operand orders and interspersed Finds.
for exponent in range(1,9):
    n=2**exponent; rng=random.Random(9203+exponent)
    for style in range(4):
        order=list(range(n)); rng.shuffle(order); ops=[]
        for step in (2**j for j in range(exponent)):
            for i in range(0,n,2*step):
                x,y=order[i],order[i+step]; ops.append((x,y) if style%2 else (y,x))
                if style>=2: ops.extend((order[rng.randrange(i,i+2*step)],-1) for _ in range(4))
            if style%2: ops.extend((v,-1) for v in order)
        ops.extend((v,-1) for v in reversed(order)); ops.extend((v,-1) for v in order)
        for rank,tie in product((False,True),('min','first')):check(n,ops,rank,tie)
# Fixed seed ordinary random mixed tapes across sizes; no search filtering.
rng=random.Random(14289617)
for i in range(850):
    n=rng.randrange(1,81); m=rng.randrange(1,301); ops=[]
    for _ in range(m):
        a=rng.randrange(n); b=-1 if rng.randrange(3)==0 else rng.randrange(n); ops.append((a,b))
    for rank,tie in product((False,True),('min','first')):check(n,ops,rank,tie)
print(json.dumps(dict(verdict='PASS',counts=dict(sorted(counts.items()))),indent=2,sort_keys=True))
