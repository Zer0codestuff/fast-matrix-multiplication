from fractions import Fraction as Q
import itertools as I, random, json
from collections import Counter
cnt=Counter()
def ck(name,x):
    assert x,name
    cnt[name]+=1
def div(n,E,f):
    b=[Q(0)]*n
    for (u,v),x in zip(E,f): b[u]+=x;b[v]-=x
    return b
def cost(a,p,f):return sum(x*abs(y)**z for x,z,y in zip(a,p,f))
def forest(n,E,w,rev=False):
    a=list(range(n))
    def root(x):
        while a[x]!=x:x=a[x]
        return x
    T=[]
    for i in sorted(range(len(E)),key=lambda i:((-w[i] if rev else w[i]),i)):
        u,v=map(root,E[i])
        if u!=v:a[u]=v;T.append(i)
    return T
def route(n,E,T,b):
    adj=[[] for _ in range(n)]
    for i in T:
        u,v=E[i];adj[u].append((v,i,1));adj[v].append((u,i,-1))
    seen=set(); f=[Q(0)]*len(E)
    def dfs(u):
        seen.add(u);s=b[u]
        for v,i,d in adj[u]:
            if v not in seen:
                t=dfs(v);f[i]=-d*t;s+=t
        return s
    for u in range(n):
        if u not in seen: assert dfs(u)==0
    assert div(n,E,f)==b
    return f
rng=random.Random(741)
for it in range(90):
    E=[(0,1),(1,2),(2,0),(2,3),(3,3)]
    p=[[rng.randrange(1,5) for j in range(1+rng.randrange(4))] for e in E]
    a=[[Q(rng.randrange(1,9),rng.randrange(1,5)) for j in ps] for ps in p]
    c=[[Q(rng.randrange(-17,18),7) for j in ps] for ps in p]
    f=[Q(rng.randrange(-11,12),5) for e in E];b=div(4,E,f)
    E1=[]; base=[];ff=[];aa=[];pp=[];new=4
    for (u,v),x,cs,ass,ps in zip(E,f,c,a,p):
        for j,(z,t,q) in enumerate(zip(cs,ass,ps)):
            w=v if j==len(cs)-1 else new
            if w==new:new+=1
            E1.append((u,w));base.append(-z);ff.append(x-z);aa.append(t);pp.append(q);u=w
    db=div(new,E1,base);b1=[x+y for x,y in zip(b+[0]*(new-4),db)]
    ck("shifted_chain_literal_demand",div(new,E1,ff)==b1)
    ck("shifted_chain_literal_cost",cost(aa,pp,ff)==sum(t*abs(x-z)**q for x,cs,ass,ps in zip(f,c,a,p) for z,t,q in zip(cs,ass,ps)))
    flat=[x-y for x,y in zip(ff,base)];off=0
    for i,ps in enumerate(p):
        for y in flat[off:off+len(ps)]:ck("series_constant_correction",y==f[i])
        off+=len(ps)
def stages(n):
    k=2
    while k<=n:
        j=k//2
        while j:
            yield [(i,i^j,(i&k)==0) for i in range(n) if (i^j)>i]
            j//=2
        k*=2
for it in range(80):
    E=[(0,1),(1,2),(2,3),(3,1),(1,4),(2,4),(4,3)]
    m=len(E);p=[rng.randrange(1,5) for _ in E];k=[0]+[144*rng.randrange(-7,8) for _ in E[1:]]
    if it%4==0:k=[0]*m
    a=[Q(2)**z for z in k];b=[Q(1),Q(-1),Q(0),Q(0),Q(0)]
    def w(s):
        return [Q(2)**int((s-z)/t) for z,t in zip(k,p)]
    order=list(range(m))+[m]
    def lin(i,s):return Q(s-k[i],p[i]) if i<m else Q(10**9)
    early=False
    for layer in stages(8):
        xs=set()
        for i,j,asc in layer:
            u,v=order[i],order[j]
            if u<m and v<m and p[u]!=p[v]:
                s=Q(k[u]*p[v]-k[v]*p[u],p[v]-p[u])
                ck("integer_crossing",s.denominator==1)
                ck("equal_line_at_crossing",lin(u,s)==lin(v,s))
                xs.add(s)
        xs=sorted(xs);lo=0;hi=len(xs)
        while lo<hi:
            mid=(lo+hi)//2;s=xs[mid];ws=w(s)
            for x,z,t in zip(ws,k,p):ck("actual_exponential_capacity",x**t*Q(2)**z==Q(2)**s)
            f=route(5,E,forest(5,E,ws,True),b)
            D=max(abs(x)/y for x,y in zip(f,ws))
            ck("true_bridge_minimax_congestion",D==1/ws[0])
            if 1<=D<=m:
                ck("ambiguous_initial_objective",cost(a,p,f)<=m**9)
                early=True;break
            if D<1:ck("strict_upper_trial",s>0);hi=mid
            else:ck("strict_lower_trial",s<0 and D>m);lo=mid+1
        if early:break
        ck("resolved_crossing_list",all(s<0 for s in xs[:lo]) and all(s>0 for s in xs[lo:]))
        for i,j,asc in layer:
            u,v=order[i],order[j]
            if ((lin(u,0),u)>(lin(v,0),v))==asc:order[i],order[j]=v,u
    if not early:
        ck("full_bitonic_order",order==sorted(range(8),key=lambda i:(lin(i,0),i)))
        f=route(5,E,forest(5,E,w(0),True),b)
        ck("order_only_initializer",cost(a,p,f)<=m**5)
for p,scale,L in I.product(I.product(range(1,5),repeat=4),[2,16,128],[32,128]):
    E=[(0,1),(0,2),(2,3),(3,1)];n=4;m=4
    w=[Q(1),Q(1,scale),Q(1,scale**2),Q(1,scale**3)]
    f=[Q(1),Q(0),Q(0),Q(0)];star=[Q(0),Q(1),Q(1),Q(1)];h=[y-x for x,y in zip(f,star)]
    a=[x**t for x,t in zip(w,p)];R=cost(a,p,f)
    ck("mixed_normalization",R==1 and cost(a,p,star)<=1)
    k=[max(w)];band=[min(w)]
    while True:
        unseen=[x for x in w if x>=band[-1]*L]
        if not unseen:break
        band.append(min(unseen))
    windows=[[i for i,x in enumerate(w) if s/L<=x<s*L] for s in band]
    for i in range(m):ck("window_multiplicity",sum(i in t for t in windows)<=2)
    for i,j in I.combinations(range(len(windows)),2):
        if (j-i)%2==0:ck("window_parity_disjoint",not set(windows[i])&set(windows[j]))
    k=max(i for i,s in enumerate(band) if s<=max(w));s=band[k];W=windows[k]
    d=[x if i in W else Q(0) for i,x in enumerate(h)];omit=[x-y for x,y in zip(h,d)]
    ck("literal_omission_bound",max(x*abs(y) for x,y in zip(w,omit))<=Q(2*m,L))
    for i in W:ck("local_actual_correction_cap",abs(s*d[i])<=2*m)
    T=forest(n,E,w);t=route(n,E,T,[-x for x in div(n,E,d)])
    for i,x in enumerate(t):
        ck("repair_only_cheap",x==0 or w[i]<s/L)
        ck("repair_normalized_bound",w[i]*abs(x)<=Q(8*m*len(W),L))
    g=[x+y for x,y in zip(f,d)];new=[x+y for x,y in zip(g,t)]
    ck("literal_exact_repair",div(n,E,new)==div(n,E,f))
    for i in W:
        z=d[i]*s;ae=w[i]/s;u=w[i]*f[i];c=u/ae
        ck("split_actual_local_cost",ae**p[i]*abs(z+c)**p[i]==abs(w[i]*g[i])**p[i])
    ck("mixed_comparator_descent",cost(a,p,g)<=cost(a,p,star)+4*16*Q(2*m*m,L))
# Mixed smooth exact dual with p=2,3,4, rational inverse powers chosen via integer ratios.
# Feasible optimum on parallel edges with common actual derivative 12, each star=1.
E=[(0,1)]*3;p=[2,3,4];a=[Q(12,t) for t in p];star=[Q(1)]*3;b=div(2,E,star)
Fstar=cost(a,p,star)
D=12*b[0]-sum((t-1)*x for x,t in zip(a,p))
ck("mixed_exact_dual_equality",D==Fstar)
for h in [Q(i,60) for i in range(-20,21)]:
    f=[1+h,1-h,Q(1)]
    ck("mixed_dual_weak",cost(a,p,f)>=D and div(2,E,f)==b)
    J=[x*t*(1 if u>=0 else -1)*abs(u)**(t-1) for x,t,u in zip(a,p,f)]
    ck("actual_derivative_on_fixed_edge",J[-1]==12)
    G=cost(a,p,f)-Fstar
    B=sum(x*(abs(u)**t-1-t*(u-1)) for x,t,u in zip(a,p,f))
    ck("actual_mixed_bregman_identity",G==B and G>=0)
print(json.dumps({"checks":sum(cnt.values()),"counts":dict(sorted(cnt.items()))},sort_keys=True,indent=2))
