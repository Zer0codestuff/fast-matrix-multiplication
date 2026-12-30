#!/usr/bin/env python3
"""Finite exact controls for the degree-multiset lower bound; no external inputs."""
from collections import Counter, defaultdict
from itertools import combinations
import hashlib, json, random

C = Counter()
rng = random.Random(2612302013)
digest = hashlib.sha256()
def ck(v, label):
    assert v, label
    C[label] += 1
def rec(x):
    digest.update((repr(x)+"\n").encode())
def pair(u,v):
    return (u,v) if u<v else (v,u)
def pairs(n,bip):
    return [(u,v) for u in range(n) for v in range(n,2*n)] if bip else list(combinations(range(n),2))
def degree(g,n,bip):
    arr=[0]*(2*n if bip else n)
    for u,v in g:
        arr[u]+=1;arr[v]+=1
    return tuple(arr)
def mult(g,n,bip):
    d=degree(g,n,bip)
    return (tuple(sorted(d[:n])),tuple(sorted(d[n:]))) if bip else tuple(sorted(d))
def balanced(j,n,bip):
    d,t=divmod(j if bip else 2*j,n)
    s=(d,)*(n-t)+(d+1,)*t
    return (s,s) if bip else s
def nbr(g,u):
    return {v if x==u else x for x,v in g if x==u or v==u}
def actual_graphs(n,bip):
    E=pairs(n,bip)
    for mask in range(1<<len(E)):
        g=frozenset(e for i,e in enumerate(E) if (mask>>i)&1)
        yield g
def all_small(n,bip):
    E=set(pairs(n,bip))
    found=defaultdict(list)
    for g in actual_graphs(n,bip):
        d=degree(g,n,bip); m=len(g); s=mult(g,n,bip)
        if s==balanced(m,n,bip):
            found[m].append(g)
            ck(mult(E-g,n,bip)==balanced(len(E)-m,n,bip),"balanced_complement")
            a,t=divmod(m if bip else 2*m,n)
            wrap=(not bip and t==n-1)
            if m<len(E):
                for u,v in sorted(E-g):
                    if d[u]==a and d[v]==a and not wrap:
                        ck(mult(g|{(u,v)},n,bip)==balanced(m+1,n,bip),"literal_low_add")
            if m:
                for u,v in sorted(g):
                    if bip:
                        old_a,old_t=divmod(m-1,n)
                        if d[u]==old_a+1 and d[v]==old_a+1:
                            ck(mult(g-{(u,v)},n,bip)==balanced(m-1,n,bip),"literal_high_delete")
                    else:
                        old_a,old_t=divmod(2*(m-1),n)
                        if old_t<=n-2 and d[u]==old_a+1 and d[v]==old_a+1:
                            ck(mult(g-{(u,v)},n,bip)==balanced(m-1,n,bip),"literal_high_delete")
        C["small_actual_graphs"]+=1
    ck(set(found)==set(range(len(E)+1)),"balanced_existence")
    if not bip and n%2 and n>=5:
        for a in range(1,(n-1)//2+1):
            if (n*a-1)%2: continue
            j=(n*a-1)//2
            A=(a-1,)+(a,)*(n-1); B=(a,)*(n-1)+(a+1,)
            Cvec=(a-1,)+(a,)*(n-3)+(a+1,)*2
            Evec=(a-1,)*2+(a,)*(n-3)+(a+1,)
            ck(balanced(j,n,False)==A and balanced(j+1,n,False)==B,"odd_boundary")
            gu=0; gv=0
            for g in found[j]:
                d=degree(g,n,False)
                for u,v in sorted(E-g):
                    if d[u]==d[v]==a:
                        ck(mult(g|{(u,v)},n,False)==Cvec,"odd_A_C");gu+=1
            es=set()
            for g in found[j+1]:
                d=degree(g,n,False)
                for u,v in sorted(g):
                    if d[u]==d[v]==a:
                        e=g-{(u,v)}
                        ck(mult(e,n,False)==Evec,"odd_B_E");es.add(e);gv+=1
            ck(gu>0 and gv>0,"odd_actual_witnesses")
            for g in es:
                d=degree(g,n,False)
                count=0
                for u,v in sorted(E-g):
                    if sorted((d[u],d[v]))==[a-1,a]:
                        ck(mult(g|{(u,v)},n,False)==Cvec,"odd_E_C");count+=1
                ck(count>0,"odd_bridge_exists")
    rec((n,bip,[(j,len(found[j])) for j in sorted(found)]))

def switches(g,uv,Q,n,bip):
    u,v=uv
    if uv not in g or uv in Q:return
    free=g-Q
    for p,r in sorted(free):
        for x,y in [(p,r)] if bip else [(p,r),(r,p)]:
            if len({u,v,x,y})!=4:continue
            add=(pair(u,y),pair(x,v)) if bip else (pair(u,x),pair(v,y))
            if any(z in g or z in Q for z in add):continue
            new=(g-{uv,pair(x,y)})|set(add)
            yield (x,y),frozenset(new)

def exact_posteriors(n,bip):
    E=pairs(n,bip); buckets=defaultdict(list)
    for g in actual_graphs(n,bip):buckets[degree(g,n,bip)].append(g)
    lists=[tuple(gs) for gs in buckets.values() if len(gs)>1 and gs[0]]
    rng.shuffle(lists)
    for gs in lists[:80]:
        for it in range(8):
            g=rng.choice(gs);uv=rng.choice(sorted(g))
            Q=frozenset(rng.sample([e for e in E if e!=uv],min(it,len(E)-1)))
            F=g&Q; compatible=[t for t in gs if t&Q==F]
            A=[t for t in compatible if uv in t]; B=set(t for t in compatible if uv not in t)
            rev=Counter();forward=[]
            D=max(degree(g,n,bip))
            for t in A:
                cnt=0
                for (x,y),out in switches(t,uv,Q,n,bip):
                    ck(out in B,"posterior_actual_membership")
                    ck(degree(out,n,bip)==degree(t,n,bip) and out&Q==F,"posterior_preserved")
                    u,v=uv
                    add=(pair(u,y),pair(x,v)) if bip else (pair(u,x),pair(v,y))
                    original=(out-set(add))|{uv,pair(x,y)}
                    ck(original==t,"literal_inverse");rev[out]+=1;cnt+=1
                forward.append(cnt)
            ck(all(k<=D*D for k in rev.values()),"posterior_reverse_D2")
            ck(sum(forward)==sum(rev.values()),"posterior_double_count")
            ck(len(A)*min(forward,default=0)<=len(B)*D*D,"posterior_exact_bound")
            rec((n,bip,len(compatible),len(A),len(B),sum(forward)))

def regular(n,D,bip):
    if bip:return frozenset((u,n+(u+s)%n) for u in range(n) for s in range(D))
    g={pair(u,(u+s)%n) for s in range(1,D//2+1) for u in range(n)}
    if D%2:g|={pair(u,u+n//2) for u in range(n//2)}
    return frozenset(g)
def large_sparse():
    for bip in (False,True):
        for n in (64,96,128,160):
            E=pairs(n,bip)
            for D in sorted({1,2,n//32}):
                g=regular(n,D,bip)
                ck(all(x==D for x in degree(g,n,bip)),"large_actual_regular")
                for it in range(6):
                    uv=rng.choice(sorted(g));u,v=uv
                    Q=set();qdeg=[0]*(2*n if bip else n)
                    cand=[e for e in E if e not in g];rng.shuffle(cand)
                    for e in cand[:n*n//16]:
                        if all(qdeg[w]<n//32 for w in e):
                            Q.add(e)
                            for w in e:qdeg[w]+=1
                    pcand=[e for e in sorted(g) if e!=uv];rng.shuffle(pcand)
                    cap=(n*D-1)//64
                    for e in pcand[:cap]:
                        if all(qdeg[w]<n//32 for w in e):
                            Q.add(e)
                            for w in e:qdeg[w]+=1
                    F=g&Q;ck(uv not in Q and qdeg[u]<=n//32 and qdeg[v]<=n//32 and 64*len(F)<n*D,"actual_cool_and_threshold")
                    cc=0
                    for (x,y),out in switches(g,uv,Q,n,bip):
                        ck(degree(out,n,bip)==degree(g,n,bip),"large_preserved_degree")
                        ck(out&Q==F and uv not in out,"large_preserved_transcript")
                        cc+=1
                    ck(4*cc>=n*D,"large_forward_count")
                    rec((n,bip,D,uv,len(Q),len(F),cc))
def balanced_real(n,bip,j):
    E=pairs(n,bip);g=set(rng.sample(E,j))
    while True:
        d=degree(g,n,bip);changed=False
        for group in (range(n),range(n,2*n)) if bip else (range(n),):
            u=max(group,key=lambda x:d[x]);v=min(group,key=lambda x:d[x])
            if d[u]>=d[v]+2:
                ws=sorted(nbr(g,u)-nbr(g,v)-{v})
                ck(bool(ws),"physical_degree_transfer_exists");w=ws[0]
                g.remove(pair(u,w));g.add(pair(v,w))
                dd=degree(g,n,bip)
                ck(sum(x*x for x in dd)<sum(x*x for x in d),"physical_balance_decrease")
                changed=True
        if not changed:break
    ck(len(g)==j and mult(g,n,bip)==balanced(j,n,bip),"larger_balanced_realization")
    return g
def dense_controls():
    for bip in (False,True):
        for n in (64,72):
            for D in (3,8,16):
                # even h for ordinary; arbitrary equal h on sides for bipartite.
                for h in (n//4,n//2,3*n//4):
                    j=n*(D-1)+h
                    if not bip:
                        if j%2:continue
                        j//=2
                    g=balanced_real(n,bip,j)
                    ds=degree(g,n,bip)
                    H={v for v,x in enumerate(ds) if x==D}
                    ck(len(H)==h*(2 if bip else 1),"literal_high_count")
                    while True:
                        cross=[(u,v) if u in H else (v,u) for u,v in sorted(g) if ((u in H)!=(v in H))]
                        change=None
                        for i,(x,s) in enumerate(cross):
                            for y,t in cross[i+1:]:
                                if len({x,s,y,t})<4 or (bip and ((x<n)==(y<n))):continue
                                if pair(x,y) not in g and pair(s,t) not in g:
                                    change=(x,s,y,t);break
                            if change:break
                        if change is None:break
                        x,s,y,t=change
                        old=sum(u in H and v in H for u,v in g)
                        g.remove(pair(x,s));g.remove(pair(y,t))
                        g.add(pair(x,y));g.add(pair(s,t))
                        ck(degree(g,n,bip)==ds,"dense_two_switch_degree")
                        ck(sum(u in H and v in H for u,v in g)==old+1,"dense_two_switch_increment")
                    eH=sum(u in H and v in H for u,v in g)
                    ck(eH*2**17>=n*n,"dense_physical_count")
                    rec((n,bip,D,h,eH))
def coupling():
    for n,bip in ((5,False),(3,True)):
        E=pairs(n,bip)
        for g in actual_graphs(n,bip):
            def run(x):
                L=list(E);trace=[];p=0
                for _ in range(min(7,len(E))):
                    idx=(p*5+len(trace)*3+1)%len(L)
                    e=L.pop(idx);a=(e in x);trace.append((e,a))
                    p=2*p+int(a)
                return trace
            t=run(g)
            for e in E:
                altered=run(g^{e})
                hit=any(x==e for x,a in t)
                ck((altered!=t)==hit,"actual_adaptive_coupling")
def arithmetic():
    # Check scaled integer debit, no approximate arithmetic.
    for n in range(64,16385):
        q=n*n//2**24
        ck(6*(8*4352*q+n*n)<8*n*n,"coupling_under_one_sixth")
        ck(2**17*q*128<=n*n,"direct_hit_under_1_128")
        ck(11*n-128>=8*n,"ordinary_switch_forward")
        ck(23*n-128>=16*n,"bip_switch_forward")
        ck(3*(128-1)>16,"dense_incidence_constant")
        if n>=2**12:
            ck(q*2**25>=n*n,"truncate_half_bound")
    for n in (64,65,66,79,96,127,256,1025):
        for d in range((n-1)//2+1):
            D=d+1
            for h in range(2,n+1):
                l=n-h+2
                if D<=n//32 and 4*h<3*n:
                    ck(64*l*(l-1-d)>=2*n*n,"sparse_low_pair_debit")
                if 32*D>n and 4*h<n:
                    ck(16*l*(l-1-d)>=2*n*n,"dense_low_pair_debit")
                if 32*D<=n and 4*h>=3*n:
                    ck(2*(h*D-(n-h)*(D-1))>=n*D,"sparse_high_pair_debit")
        for a in range(1,(n-1)//2+1):
            ck(4*(n-1)*(n-2-a)>=n*n,"odd_nonedge_debit")
            ck(4*((n-2)*a-1)>=n*(a+1),"odd_edge_debit")

for n in (3,4,5,6):all_small(n,False)
for n in (2,3,4):all_small(n,True)
exact_posteriors(6,False);exact_posteriors(4,True)
large_sparse()
dense_controls()
coupling()
arithmetic()
print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values()),"record_sha256":digest.hexdigest()},sort_keys=True,indent=2))

