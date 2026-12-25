from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
import random,json

def mat(rows): return [[F(v) for v in x] for x in rows]
def inv(a):
    n=len(a)
    if not n:return []
    t=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(a)]
    for j in range(n):
        k=next(k for k in range(j,n) if t[k][j])
        t[j],t[k]=t[k],t[j]
        z=t[j][j];t[j]=[x/z for x in t[j]]
        for k in range(n):
            if k!=j:
                z=t[k][j];t[k]=[x-z*y for x,y in zip(t[k],t[j])]
    return [r[n:] for r in t]
def mul(a,b):
    if not a:return []
    return [[sum((x*y for x,y in zip(row,c)),F(0)) for c in zip(*b)] for row in a]
def sub(a,i,j):return [[a[u][v] for v in j] for u in i]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c):return [[F(c)*v for v in r] for r in a]
def ident(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def fromw(w):
    n=len(w)-1
    return [[sum(w[i],F(0)) if i==j else -w[i][j] for j in range(n)] for i in range(n)]
def froma(a):
    n=len(a);w=[[F(0)]*(n+1) for _ in range(n+1)]
    for i in range(n):
        for j in range(n):
            if i!=j:w[i][j]=-a[i][j]
        w[i][n]=sum(a[i])
    return w
def det(a):
    if not a:return F(1)
    t=[row[:] for row in a];d=F(1);n=len(t)
    for i in range(n):
        k=next((k for k in range(i,n) if t[k][i]),None)
        if k is None:return F(0)
        if k!=i:t[i],t[k]=t[k],t[i];d=-d
        z=t[i][i];d*=z
        for k in range(i+1,n):
            q=t[k][i]/z
            for j in range(i+1,n):t[k][j]-=q*t[i][j]
            t[k][i]=0
    return d

def banks(a,H,step=None):
    n=len(a);I=[i for i in range(n) if i not in H];h=len(H)
    w=froma(a);b=inv(sub(a,I,I))
    if step:b=[[v//step*step for v in r] for r in b]
    WIH=sub(w,I,H);WHI=sub(w,H,I)
    K=mul(b,WIH);L=mul(WHI,b);T=mul(WHI,mul(b,sub(w,I,H+[n])))
    sw=[[F(0)]*(h+1) for _ in range(h+1)]
    for i,u in enumerate(H):
        for j,v in enumerate(H+[n]):
            if i!=j:sw[i][j]=w[u][v]+T[i][j]
    E=[[F(0)]*n for _ in range(n)];C=[[F(0)]*h for _ in range(n)];D=[[F(0)]*n for _ in H]
    for i,u in enumerate(I):
        for j,v in enumerate(I):E[u][v]=b[i][j]
        C[u]=K[i][:]
        for j in range(h):D[j][u]=L[j][i]
    for j,u in enumerate(H):C[u][j]=1;D[j][u]=1
    return sw,E,C,D

def forest(w,roots):
    n=len(w);s=[i for i in range(n) if i not in roots]
    for v in product(*[[j for j in range(n) if w[i][j]>0] for i in s]):
        d=dict(zip(s,v));ends=[]
        for i in s:
            x=i;seen=set()
            while x not in roots and x not in seen:seen.add(x);x=d[x]
            if x not in roots:break
            ends.append(x)
        else:
            p=F(1)
            for i,j in d.items():p*=w[i][j]
            yield tuple(sorted(d.items())),dict(zip(s,ends)),p

def trace(w,H):
    n=len(w)-1;I=[i for i in range(n) if i not in H];a=fromw(w);Q=[]
    sw,_,_,_=banks(a,H)
    b=inv(sub(a,I,I));T=mul(sub(w,H,I),mul(b,sub(w,I,H+[n])))
    for i,u in enumerate(H):
        d=sum(w[u]);Q.append([(w[u][v]+T[i][j])/d for j,v in enumerate(H+[n])])
        assert sum(Q[-1])==1
    Q.append([F(0)]*len(H)+[F(1)])
    for i,u in enumerate(H):
        for j in range(len(H)+1):
            if i!=j:assert Q[i][j]*sum(w[u])==sw[i][j]
    return Q

def wilson(Q,roots,first):
    n=len(Q);res={};order=[first]+[i for i in range(n) if i!=first]
    @lru_cache(None)
    def green(active,s):
        a=[[F(i==j)-Q[i][j] for j in active] for i in active]
        return inv(a)[active.index(s)][active.index(s)]
    def paths(s,active,tree):
        z=green(tuple(sorted(active)),s)
        for t in range(n):
            c=z*Q[s][t]
            if not c:continue
            if t in tree:yield ((s,t),),c
            elif t in active and t!=s:
                for p,e in paths(t,active-{s},tree):yield ((s,t),)+p,c*e
    def rec(tree,edges,weight):
        if len(tree)==n:
            t=tuple(sorted(edges));res[t]=res.get(t,F(0))+weight;return
        s=next(i for i in order if i not in tree)
        pp=list(paths(s,set(range(n))-tree,tree))
        assert sum(x for _,x in pp)==1
        for p,c in pp:rec(tree|{u for u,v in p},edges+list(p),weight*c)
    rec(set(roots),[],F(1));assert sum(res.values())==1
    return res

def near(w,H,u,v,D):
    # shortest simple path with interior outside H and ground
    n=len(w)-1;seen={u};front=[u]
    for k in range(D):
        nxt=[]
        for x in front:
            for y in range(n+1):
                if not w[x][y]:continue
                if y==v:return True
                if y not in seen and y not in H and y!=n:seen.add(y);nxt.append(y)
        front=nxt
    return False

def last_exit(path):
    ans=[path[0]]
    while ans[-1]!=path[-1]:
        k=max(i for i,v in enumerate(path) if v==ans[-1])
        ans.append(path[k+1])
    return ans

rng=random.Random(582791);count={x:0 for x in ('graphs','hub_sets','trace_rows','forest_laws','forest_atoms','conditioned_numerators','forest_ratio_checks','positive_bad_mass','nested_expansion_entries','nonzero_pruned_rates','fixed_triples','long_segments','exponent_stages')}
for z in range(13):
    n=6;w=[[F(0)]*(n+1) for _ in range(n+1)]
    # chain to ground, backward cycles, variable contacts and reducible cases
    for i in range(n):
        w[i][i+1]=F(rng.randint(1,5))
        for j in range(n+1):
            if i!=j and (z%3!=0 or j>i) and rng.random()<.30:w[i][j]=F(rng.randint(1,20))
    a=fromw(w);g=inv(a);count['graphs']+=1
    for Ht in combinations(range(n),3):
        H=list(Ht);h=len(H);count['hub_sets']+=1
        sw,E,C,D=banks(a,H);s=fromw(sw);si=inv(s)
        assert add(E,mul(mul(C,si),D))==g
        Q=trace(w,H);count['trace_rows']+=h
        Z0=det(s)
        # use coarser scale to force truncations; exact graph, some may singular
        sr,Er,Cr,Dr=banks(a,H,F(1,256));ar=fromw(sr);zr=det(ar)
        for i in range(h):
            for j in range(h+1):
                if sr[i][j]==0<sw[i][j]:count['nonzero_pruned_rates']+=1
                assert 0<=sr[i][j]<=sw[i][j]
        for roots in [{h}]+[{h,k} for k in range(h)]:
            fs=list(forest(sw,roots));Z=sum(t for _,_,t in fs)
            r=list(forest(sr,roots));Zr=sum(t for _,_,t in r)
            assert Z>0 and Zr<=Z
            if len(roots)==1:assert Z==Z0
            else:
                k=next(x for x in roots if x!=h);J=[i for i in range(h) if i!=k]
                assert Z==det(sub(s,J,J))
            for first in range(h):
                if first in roots:continue
                law=wilson(Q,roots,first);count['forest_laws']+=1
                assert law=={t:wt/Z for t,_,wt in fs}
                count['forest_atoms']+=len(law)
                if len(roots)==2:
                    Zik=sum(wt for t,ends,wt in fs if ends[first]==k)
                    assert Zik==si[first][k]*Z0
                    if Zik:
                        # conditioning first walk's reached root, same numerator distribution
                        con={t:c/(Zik/Z) for t,c in law.items() if dict(next(e for tt,e,wt in fs if tt==t))[first]==k}
                        assert con=={t:wt/Zik for t,e,wt in fs if e[first]==k}
                        count['conditioned_numerators']+=1
            nearset={(i,j) for i in range(h) for j in range(h+1) if i!=j and near(w,H,H[i],(H+[n])[j],2)}
            ratio=min([sr[i][j]/sw[i][j] for i,j in nearset if sw[i][j]]+[F(1)])
            wtprime={t:wt for t,e,wt in r}
            # denominator and every positive conditional numerator
            subsets=[fs]
            if len(roots)==2:subsets += [[(t,e,wt) for t,e,wt in fs if i==k or e.get(i)==k] for i in range(h)]
            for fsub in subsets:
                total=sum(wt for t,e,wt in fsub);good=sum(wt for t,e,wt in fsub if all(edge in nearset for edge in t))
                got=sum(wtprime.get(t,F(0)) for t,e,wt in fsub)
                assert ratio**h*good<=got<=total
                count['forest_ratio_checks']+=1
                count['positive_bad_mass']+=int(total>good>0)
        # two-stage factorization with separate ordinary dyadic scales
        sw,E,C,D=banks(a,H,F(1,2**25));S=fromw(sw);q=2**25;A1=scale(S,q);S2,E2,C2,D2=banks(A1,[1],F(1,2**45));q2=2**45;A2=scale(fromw(S2),q2)
        X2=inv(A2);X1=add(E2,scale(mul(mul(C2,X2),D2),q2));X0=add(E,scale(mul(mul(C,X1),D),q))
        Y=add(add(E,scale(mul(mul(C,E2),D),q)),scale(mul(mul(mul(C,C2),X2),mul(D2,D)),q*q2))
        assert X0==Y
        for i in range(n):
            for j in range(n):
                assert (X0[i][j]==0 if g[i][j]==0 else abs(X0[i][j]-g[i][j])<=g[i][j]/1000)
                count['nested_expansion_entries']+=1
# Exact last-exit path witness containment, all possible stop roots sampled from small fixed full paths.
n=12
for _ in range(90):
    full=[0]+[rng.randrange(n) for _ in range(70)]+[n]
    for h in (2,4,6):
        H={0}|set(rng.sample(range(1,n),h-1))
        tree={n}|set(rng.sample(sorted(H-{0}),rng.randrange(0,h)))
        stop=next(i for i,v in enumerate(full) if v in tree)
        t=full[stop];assert full.index(t)==stop
        tr=[v for v in full[:stop+1] if v in H or v==n];er=last_exit(tr)
        for u,v in zip(er,er[1:]):
            k=max(i for i in range(stop) if full[i]==u);l=next(i for i in range(k+1,stop+1) if full[i] in H or full[i]==n)
            assert full[l]==v and all(w not in H and w!=n for w in full[k+1:l])
            count['fixed_triples']+=1
            for D in (2,3,4):
                if len(set(full[k+1:l]))>=D:
                    witness=list(dict.fromkeys(full[k+1:stop+1]))[:D]
                    assert len(witness)==D and not set(witness)&(H|{n})
                    count['long_segments']+=1
p=F(1);stages=[]
for _ in range(6):
    q=p-F(1,2)+1/(4*p)
    assert q-F(1,2)==(p-F(1,2))**2/p and 1+p+1/(4*p)+1-q==F(5,2)
    stages.append(str(q));p=q;count['exponent_stages']+=1
assert count['positive_bad_mass']>0 and count['long_segments']>0
print(json.dumps({'checked':count,'exact_shape_recurrence':stages[:4]},sort_keys=True,indent=2))
