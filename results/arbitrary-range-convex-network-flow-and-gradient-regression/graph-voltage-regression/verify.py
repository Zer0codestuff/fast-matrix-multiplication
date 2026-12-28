from fractions import Fraction as Q
import itertools as I, random, json
from collections import Counter
cnt=Counter()
def ck(name,x):
    assert x,name
    cnt[name]+=1
def bv(E,x):return [x[u]-x[v] for u,v in E]
def dv(n,E,f):
    b=[Q(0)]*n
    for (u,v),x in zip(E,f):b[u]+=x;b[v]-=x
    return b
def hub(u,mu):return u*u/(2*mu) if abs(u)<=mu else abs(u)-mu/2
def grad(u,mu):return min(1,max(-1,u/mu))
def psi(u,p,mu):return hub(u,mu) if p==1 else abs(u)**p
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
def integrate(n,E,T,vals):
    adj=[[] for _ in range(n)]
    for i in T:
        u,v=E[i];adj[u].append((v,vals[i]));adj[v].append((u,-vals[i]))
    x=[None]*n
    def dfs(u):
        for v,h in adj[u]:
            if x[v] is None:x[v]=x[u]-h;dfs(v)
    for u in range(n):
        if x[u] is None:x[u]=Q(0);dfs(u)
    return x
def route(n,E,T,b):
    adj=[[] for _ in range(n)]
    for i in T:
        u,v=E[i];adj[u].append((v,i,1));adj[v].append((u,i,-1))
    seen=set();f=[Q(0)]*len(E)
    def dfs(u):
        seen.add(u);s=b[u]
        for v,i,d in adj[u]:
            if v not in seen:
                t=dfs(v);f[i]=-d*t;s+=t
        return s
    for u in range(n):
        if u not in seen:assert dfs(u)==0
    assert dv(n,E,f)==b
    return f
rng=random.Random(2741)
E=[(0,1),(1,2),(2,3),(3,4),(4,0),(0,2),(1,4),(3,0)]
n=5;m=len(E)
for _ in range(140):
    x=[Q(rng.randrange(-6,7),3) for i in range(n)]
    r=[Q(rng.randrange(-4,5),4) for e in E]
    c=[a-b for a,b in zip(bv(E,x),r)]
    p=[rng.randrange(1,5) for e in E];pow2=[144*rng.randrange(-4,5) for e in E]
    for s in [-144,0,144]:
        cap=[Q(2)**((s-z)//q) for z,q in zip(pow2,p)]
        for ca,z,q in zip(cap,pow2,p):ck("capacity_literal_power",ca**q*Q(2)**z==Q(2)**s)
        T=forest(n,E,cap,False);xt=integrate(n,E,T,c);rt=[a-b for a,b in zip(bv(E,xt),c)]
        for i in T:ck("exact_forest_offset_fit",rt[i]==0)
        ck("weighted_chord_comparator",max(abs(z)/w for z,w in zip(rt,cap))<=(m+1)*max(abs(z)/w for z,w in zip(r,cap)))
for _ in range(220):
    w=[Q(2)**rng.randrange(-9,10) for e in E];L=Q(4)
    h=[Q(rng.randrange(-10,11),7) for i in range(n)]
    smax=max(abs(x)*y for x,y in zip(bv(E,h),w))
    if smax>2:h=[x/smax for x in h]
    H=bv(E,h)
    bands=[min(w)]
    while True:
        unseen=[x for x in w if x>=bands[-1]*L]
        if not unseen:break
        bands.append(min(unseen))
    W=[[i for i,x in enumerate(w) if s/L<=x<s*L] for s in bands]
    cuts=[];levels=sorted(set(h));charge=Q(0);om=[Q(0)]*m
    dd=[[Q(0)]*n for s in bands]
    target=[[Q(0)]*m for s in bands]
    for l,r in zip(levels,levels[1:]):
        z=[r-l if v>=r else Q(0) for v in h];d=bv(E,z)
        inds=[i for i,a in enumerate(d) if a]
        if not inds:continue
        wm=max(w[i] for i in inds);k=max(k for k,s in enumerate(bands) if s<=wm)
        charge+=(r-l)*wm
        for i,a in enumerate(d):
            ck("signed_level_cut",a*H[i]>=0)
            if w[i]>=L*bands[k]:ck("zero_heavy_cut",a==0)
            if i in W[k]:target[k][i]+=a
            else:om[i]+=a
        dd[k]=[u+v for u,v in zip(dd[k],z)]
    ck("cut_charge",charge<=sum(a*abs(b) for a,b in zip(w,H)))
    for i in range(m):
        ck("literal_cut_omission",sum(t[i] for t in target)+om[i]==H[i])
        ck("weighted_omission",abs(om[i])*w[i]<=charge/L)
    # Construct persistent merge tree, query literal heavy components, add anchored window corrections at nodes.
    children=[None]*n;leaves=[{i} for i in range(n)];a=list(range(n));nodes=list(range(n))
    def root(i):
        while a[i]!=i:i=a[i]
        return i
    es=sorted(range(m),key=lambda i:-w[i]);ptr=0;adds=[Q(0)]*n;lift=[Q(0)]*n
    for k in reversed(range(len(bands))):
        s=bands[k]
        while ptr<m and w[es[ptr]]>=L*s:
            u,v=E[es[ptr]];u=root(u);v=root(v);ptr+=1
            if u!=v:
                j=len(nodes);j=len(children);U,V=nodes[u],nodes[v]
                children.append((U,V));leaves.append(leaves[U]|leaves[V]);adds.append(Q(0));a[u]=v;nodes[v]=j
        lab=[nodes[root(i)] for i in range(n)]
        rep={lab[u] for i in W[k] for u in E[i]}
        vals={j:dd[k][next(iter(leaves[j]))] for j in rep}
        adj={j:[] for j in rep}
        for i in W[k]:
            u,v=map(lambda z:lab[z],E[i]);adj[u].append(v);adj[v].append(u)
        seen=set();anch={}
        for j in sorted(rep):
            if j in seen:continue
            base=vals[j];stk=[j];seen.add(j)
            while stk:
                q=stk.pop();anch[q]=vals[q]-base
                for v in adj[q]:
                    if v not in seen:seen.add(v);stk.append(v)
        z=[anch.get(lab[i],Q(0)) for i in range(n)];dz=bv(E,z)
        for i in range(m):
            if w[i]>=L*s:ck("actual_lift_heavy_zero",dz[i]==0)
            if i in W[k]:ck("actual_quotient_retained",dz[i]==target[k][i])
        for j,v in anch.items():adds[j]+=v
        for i in range(n):lift[i]+=z[i]
        bound=max([abs(dz[i]) for i in W[k]]+[Q(0)])
        for i in range(m):
            if w[i]<s/L:ck("cheap_spill_cap",w[i]*abs(dz[i])<=2*bound*len(W[k])*s/L)
    # every merge node is created after its children; propagate ancestor adds once
    for j in reversed(range(n,len(children))):
        for q in children[j]:adds[q]+=adds[j]
    for i in range(n):ck("literal_merge_tree_accumulation",adds[i]==lift[i])
# Fenchel actual dual, each cap-arc has unconstrained quadratic derivative even p=1 saturation.
E=[(0,1),(1,2),(2,0)];n=3;mu=Q(1,3)
for p in I.product([1,2],repeat=3):
    for t in [Q(-3),Q(3)]:
        x=[Q(1,2),Q(-1,4),Q(0)];z=bv(E,x);lam=Q(1,10)
        cap=[2*lam*q for q in z];yp=[t-y for y in cap];A=[];d=[];g=[];P=[]
        for i,(q,y,zz) in enumerate(zip(p,yp,z)):
            if q==1:
                a=abs(y);u=(mu+1)*(1 if y>0 else -1);A.append(a);d.append(zz-u/a);g.append(mu*y*y/(2*a*a));P.append(hub(u,mu))
                ck("huber_saturated_gradient",a*grad(u,mu)==y)
                ck("huber_fenchel_equality",P[-1]+g[-1]==(zz-d[-1])*y)
            else:
                a=Q(2);u=y/(2*a);A.append(a);d.append(zz-u/a);g.append(y*y/(4*a*a));P.append(u*u)
                ck("power_fenchel_equality",P[-1]+g[-1]==(zz-d[-1])*y)
            ck("cap_actual_voltage_derivative",cap[i]/(2*lam)==zz)
        ck("actual_local_dual_circulation",dv(n,E,[a+b for a,b in zip(cap,yp)])==[0]*n)
        primal=sum(P)+lam*sum(q*q for q in z);dual=sum(g)+sum(q*y for q,y in zip(d,yp))+sum(y*y/(4*lam) for y in cap)
        ck("local_actual_strong_duality",primal==-dual)
        for eps in [Q(1,100),Q(1,1000)]:
            # perturb into Huber box; compensate exactly in cap parallel arc
            err=[eps*(1 if y>0 else -1) for y in yp];yh=[y-a for y,a in zip(yp,err)];ch=[y+a for y,a in zip(cap,err)]
            gh=[mu*y*y/(2*a*a) if q==1 else y*y/(4*a*a) for q,y,a in zip(p,yh,A)]
            D=sum(gh)+sum(q*y for q,y in zip(d,yh))+sum(y*y/(4*lam) for y in ch);gap=D-dual
            ck("actual_dual_weak_and_cap_bregman",gap>=max(e*e/(4*lam) for e in err))
            zz=bv(E,integrate(n,E,[0,1],[y/(2*lam) for y in ch]))
            for a,b in zip(zz,z):ck("cap_tree_decoder", (a-b)**2 <= 9*gap/lam)
# Actual maximum-weight circulation repair and simultaneous absolute caps.
E=[(0,1),(1,2),(2,0),(0,2),(2,3),(3,0)];n=4;m=len(E)
for _ in range(150):
    w=[Q(2)**rng.randrange(-12,13) for e in E];base=[Q(0)]*m
    # actual two cycles, small enough to lie in all normalized boxes
    for J in [[0,1,2],[3,4,5]]:
        c=min(w[i] for i in J)/2
        for i in J:base[i]+=c
    err=[Q(rng.randrange(-3,4),100)*a for a in w];raw=[x+y for x,y in zip(base,err)]
    T=forest(n,E,w,True);repair=route(n,E,T,dv(n,E,raw));yh=[x-y for x,y in zip(raw,repair)]
    d0=max(abs(x)/a for x,a in zip(err,w));z=(m+1)*d0
    for i in range(m):
        ck("max_weight_normalized_repair",abs(repair[i])<=m*d0*w[i])
        ck("normalized_repair_and_scaling_cap",abs(yh[i]/(1+z))<=w[i])
    ck("actual_repaired_circulation",dv(n,E,yh)==[0]*n)
    ck("actual_scaled_circulation",dv(n,E,[a/(1+z) for a in yh])==[0]*n)
for x,vstar in I.product([Q(i,3) for i in range(-10,11)],[Q(i,7) for i in range(-7,8)]):
    v=grad(x,mu);gap=mu*(vstar*vstar-v*v)/2-x*(vstar-v)
    ck("huber_endpoint_bregman",gap>=mu*(vstar-v)**2/2)
    ck("huber_uniform_loss",0<=abs(x)-hub(x,mu)<=mu/2)
print(json.dumps({"checks":sum(cnt.values()),"counts":dict(sorted(cnt.items()))},indent=2,sort_keys=True))
