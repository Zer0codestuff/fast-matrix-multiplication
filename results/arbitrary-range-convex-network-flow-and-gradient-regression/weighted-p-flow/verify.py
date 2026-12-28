from fractions import Fraction as Q
import random,json
from collections import Counter
rng=random.Random(492631)
cnt=Counter()
def ok(k,c=True):
    assert c,k
    cnt[k]+=1
def div(n,E,f):
    v=[Q(0)]*n
    for (a,b),x in zip(E,f):
        v[a]+=x;v[b]-=x
    return v
def add(a,b):return [x+y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def cost(w,f,p):return sum(abs(x*y)**p for x,y in zip(w,f))
def forest(n,E,w):
    par=list(range(n));idx=[]
    def find(a):
        while par[a]!=a:a=par[a]
        return a
    for j in sorted(range(len(E)),key=lambda i:(w[i],i)):
        a,b=map(find,E[j])
        if a!=b:par[a]=b;idx.append(j)
    return idx
def labels(n,E,keep):
    par=list(range(n))
    def find(a):
        while par[a]!=a:a=par[a]
        return a
    for j in keep:
        a,b=map(find,E[j]);par[a]=b
    return list(map(find,range(n)))
def treeflow(n,E,T,b):
    b=list(b);adj=[[] for _ in range(n)];out=[Q(0)]*len(E)
    for j in T:
        u,v=E[j];adj[u].append((v,j,1));adj[v].append((u,j,-1))
    seen=set()
    for root in range(n):
        if root in seen:continue
        order=[(root,-1,-1,0)];seen.add(root)
        for u,pa,j,sign in order:
            for v,j2,sg in adj[u]:
                if v not in seen:seen.add(v);order.append((v,u,j2,-sg))
        for u,pa,j,sg in reversed(order):
            if pa<0:assert b[u]==0
            else:
                out[j]=sg*b[u];b[pa]+=b[u]
    return out
def cycles(n,E,h):
    left=list(map(abs,h));sign=[1 if x>=0 else -1 for x in h]
    ed=[e if s==1 else e[::-1] for e,s in zip(E,sign)]
    result=[]
    while any(left):
        start=ed[next(j for j,x in enumerate(left) if x)][0]
        v=start;vs=[];path=[]
        while v not in vs:
            vs.append(v);j=next(j for j,x in enumerate(left) if x and ed[j][0]==v)
            path.append(j);v=ed[j][1]
        js=path[vs.index(v):];gamma=min(left[j] for j in js)
        result.append((js,gamma,sign))
        for j in js:left[j]-=gamma
    return result
def bands(w,L):
    s=[]
    for a in sorted(w):
        if not s or a>=L*s[-1]:s.append(a)
    return s
for case in range(84):
    n=3+case%7
    E=[(i,rng.randrange(i)) for i in range(1,n)]
    for j in range(3+case%8):
        u,v=rng.sample(range(n),2);E.append((u,v))
    m=len(E);L=Q(2**30)
    # Exact huge spread, near-boundary values, four isolated scale jumps.
    levels=[rng.randrange(7) for _ in E]
    w=[Q(2)**(100*lev+rng.randrange(29,34))*rng.choice([Q(1),Q(3,2),Q(7,4)]) for lev in levels]
    T=forest(n,E,w)
    ss=bands(w,L)
    wins=[[j for j,a in enumerate(w) if s/L<=a<L*s] for s in ss]
    ok('lifetime_count',sum(map(len,wins))<=2*m)
    for k,W in enumerate(wins):
        for l in range(k):
            if k%2==l%2:ok('disjoint_parity',not set(W)&set(wins[l]))
        cheap=[j for j,a in enumerate(w) if a<ss[k]/L]
        la=labels(n,E,cheap);lt=labels(n,E,set(T)&set(cheap))
        for u in range(n):
            for v in range(n):ok('threshold_forest_equivalence',(la[u]==la[v])==(lt[u]==lt[v]))
    f=[Q(rng.randrange(-7,8),rng.randrange(1,8)) for _ in E]
    b=div(n,E,f);g=treeflow(n,E,T,b)
    ok('physical_tree_demand',div(n,E,g)==b)
    for p in (1,2,3,4):
        ok('tree_initial_ratio',cost(w,g,p)<=m**p*cost(w,f,p))
    # Make a nontrivial circulation using arbitrary off-tree edge values and exact tree repair.
    z=[Q(0) if j in T else Q(rng.randrange(-7,8),rng.randrange(1,8)) for j in range(m)]
    z=add(z,treeflow(n,E,T,[-x for x in div(n,E,z)]))
    ok('physical_circulation',not any(div(n,E,z)))
    other=add(f,z)
    for p in (1,2,3,4):
        if cost(w,other,p)<=cost(w,f,p):old,new=f,other
        else:old,new=other,f
        h=sub(new,old);F=cost(w,old,p);G=F-cost(w,new,p)
        if not F:continue
        bank=cycles(n,E,h)
        d=[[Q(0)]*m for _ in ss];lost=[Q(0)]*m;check=[Q(0)]*m
        for js,gamma,sign in bank:
            jmax=max(js,key=lambda j:w[j]);k=max(i for i,s in enumerate(ss) if s<=w[jmax])
            for j in js:
                val=gamma*sign[j];check[j]+=val
                if j in wins[k]:d[k][j]+=val
                else:
                    ok('literal_cheap_omission',w[j]*L<w[jmax] or w[j]*L==w[jmax])
                    lost[j]+=val
        ok('cycle_exact_reconstruction',check==h)
        ok('retained_and_omitted_exact',add([sum(v[j] for v in d) for j in range(m)],lost)==h)
        ok('physical_omitted_p_norm',cost(w,lost,p)*L**p<=m**p*cost(w,h,p))
        diff=[];rep=[]
        for k,val in enumerate(d):
            cheap=[j for j,a in enumerate(w) if a<ss[k]/L]
            labs=labels(n,E,cheap)
            proj=div(n,[(labs[u],labs[v]) for u,v in E],val)
            ok('quotient_exact_balance',not any(proj))
            for j in wins[k]:
                ok('actual_comparator_cap',(ss[k]*abs(val[j]))**p<=(2*m)**p*F)
                # shifted split flow with arbitrary normalized rational offset, literal baseline.
                c=Q(rng.randrange(-10,11),3);zz=ss[k]*val[j]
                u,v=E[j];d0=div(n+1,[(u,n),(n,v)],[Q(0),c])
                d1=div(n+1,[(u,n),(n,v)],[zz,zz+c])
                ok('literal_split_shift',sub(d1,d0)==div(n+1,[(u,v)],[zz]))
            # keep zero if better; actual parity step and exact tree correction.
            if cost(w,add(old,val),p)>F:val=[Q(0)]*m
            diff.append(cost(w,add(old,val),p)-F);d[k]=val
            t=treeflow(n,E,T,[-x for x in div(n,E,val)])
            for j,x in enumerate(t):
                if x:ok('repair_only_strictly_cheap',w[j]<ss[k]/L)
            rep.append(t)
            ok('actual_repair_norm',cost(w,t,p)*L**p<=m**p*(8*m*len(wins[k]))**p*F)
        parity=min((0,1),key=lambda c:sum(diff[k] for k in range(c,len(ss),2)))
        MOVE=[sum(d[k][j] for k in range(parity,len(ss),2)) for j in range(m)]
        REPAIR=[sum(rep[k][j] for k in range(parity,len(ss),2)) for j in range(m)]
        t=treeflow(n,E,T,[-x for x in div(n,E,MOVE)])
        ok('one_sweep_equals_all',t==REPAIR)
        ok('exact_new_demand',div(n,E,add(add(old,MOVE),t))==b)
        ok('disjoint_actual_cost_additivity',cost(w,add(old,MOVE),p)-F==sum(diff[k] for k in range(parity,len(ss),2)))
        Cp=p*2**p
        ok('global_descent_from_comparator',2*(cost(w,add(old,MOVE),p)-F)<=-G+2*Cp*m/L*F)
        ok('total_repair_bound',cost(w,t,p)*L**p<=(8*m**3)**p*F)
    # Known exact p=2 optimizer and actual MST-integrated dual after perturbation.
    xx=[Q(rng.randrange(-4,5)) for _ in range(n)]
    star=[(xx[u]-xx[v])/a**2 for (u,v),a in zip(E,w)]
    bb=div(n,E,star);zz=[x/(1+max(map(abs,z)))*min(w)**2 for x in z]
    ff=add(star,zz);ok('dual_actual_feasibility',div(n,E,ff)==bb)
    grad=[a*a*x for a,x in zip(w,ff)]
    pot=[None]*n;adj=[[] for _ in range(n)]
    for j in T:
        u,v=E[j];adj[u].append((v,-grad[j]));adj[v].append((u,grad[j]))
    pot[0]=Q(0);stack=[0]
    for u in stack:
        for v,dv in adj[u]:
            if pot[v] is None:pot[v]=pot[u]+dv;stack.append(v)
    vh=[(pot[u]-pot[v])/a for (u,v),a in zip(E,w)]
    vs=[a*x for a,x in zip(w,star)];vv=[a*x for a,x in zip(w,ff)]
    ok('actual_gradient_tree_transfer',sum((a-b)**2 for a,b in zip(vh,vs))<=m*m*sum((a-b)**2 for a,b in zip(vv,vs)))
    primal=cost(w,ff,2)/2;op=cost(w,star,2)/2
    dual=sum(a*b for a,b in zip(bb,pot))-sum(x*x for x in vh)/2
    ok('physical_dual_gap_identity',op-dual==sum((a-b)**2 for a,b in zip(vh,vs))/2 and dual<=op<=primal)
for m in range(2,32):
    for eps in (Q(1,2),Q(1,13),Q(1,1000)):
        q=2
        while Q(2*m,2**q)>eps/100:q+=1
        ok('literal_soft_cap_comparator',2*m*Q(1,2)**q<=eps/100)
        ok('literal_soft_cap_bound',Q(8*m,4*m)**q>=2)
        for p in (1,2,3,4):
            cp=p*2**p;L=10**4*(1+cp)*m**3/eps
            ok('relative_error_ledger',eps/100+cp*(m+8*m**3)/L<=eps/50)
        for v in (Q(-9,2),Q(-1,3),Q(0),Q(4,3)):
            for a,b in ((Q(1,7),Q(2,9)),(Q(-1,5),Q(-3,4))):
                for p in (1,2,3,4):
                    ok('convex_same_sign_increment',abs(v+a)**p+abs(v+b)**p-2*abs(v)**p<=abs(v+a+b)**p-abs(v)**p)
print(json.dumps({'exact_controls':dict(sorted(cnt.items())),'total':sum(cnt.values())},sort_keys=True,indent=2))
