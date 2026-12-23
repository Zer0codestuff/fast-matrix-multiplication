from itertools import product,combinations
import random,json
from collections import Counter
cnt=Counter()
Q=[0,1,2,4,8,16,32]
P=[0,1,2,3]
def rn(x):return min(Q,key=lambda v:(abs(v-x),v))
def ev(t,p,h=(),ron=True):
    if isinstance(t,int):
        v=p[t];return rn(v) if ron else v
    if isinstance(t,str):return h[int(t)]
    return rn(ev(t[0],p,h,ron)+ev(t[1],p,h,ron))
def tag(t,p,h=(),ron=True):return rn(ev(t,p,h,ron))
def leaves(t):
    if isinstance(t,int):return [t]
    if isinstance(t,str):return []
    return leaves(t[0])+leaves(t[1])
def cert(t,p,h=(),ron=True):
    if isinstance(t,int):return {t}
    if isinstance(t,str):return set()
    a,b=t;v=tag(t,p,h,ron)
    if tag(a,p,h,ron)==v:return cert(a,p,h,ron)
    if tag(b,p,h,ron)==v:return cert(b,p,h,ron)
    assert tag(a,p,h,ron)<v and tag(b,p,h,ron)<v
    return cert(a,p,h,ron)|cert(b,p,h,ron)
def tree(ids,kind,rng):
    if len(ids)==1:return ids[0]
    k=1 if kind==0 else len(ids)//2 if kind==1 else rng.randrange(1,len(ids))
    return tree(ids[:k],kind,rng),tree(ids[k:],kind,rng)
def partition(t,L):
    groups=[]
    def add(expr,dep):
        idx=len(groups);groups.append((expr,dep));return idx
    def rec(t):
        sz=len(leaves(t))
        if sz<2*L and (isinstance(t,int) or all(len(leaves(c))<L for c in t)):
            return add(t,[])
        if isinstance(t,int):return add(t,[])
        big=[len(leaves(c))>=L for c in t]
        if all(big):return add(('0','1'),[rec(t[0]),rec(t[1])])
        # Walk maximal unary chain, storing each off-core subtree.
        chain=[]
        while not isinstance(t,int):
            big=[len(leaves(c))>=L for c in t]
            if sum(big)!=1:break
            j=big.index(True);chain.append((j,t[1-j]));t=t[j]
        b=rec(t)
        expr='0';sz=0
        for j,sib in reversed(chain):
            expr=(expr,sib) if j==0 else (sib,expr)
            sz+=len(leaves(sib))
            if sz>=L:b=add(expr,[b]);expr='0';sz=0
        if sz:b=add(expr,[b])
        return b
    root=rec(t)
    return groups,root
rng=random.Random(274166)
for n in range(2,70):
    for kind in range(3):
        t=tree(list(range(n)),kind,rng)
        for L in (2,3,7,13):
            groups,root=partition(t,L)
            assert root==len(groups)-1
            assert len(groups)<=5*(1+n//L)
            assert sorted(k for g,_ in groups for k in leaves(g))==list(range(n))
            for idx,(expr,dep) in enumerate(groups):
                assert len(leaves(expr))<2*L or n<L
                assert len(dep)<=2 and all(x<idx for x in dep)
                cnt['cluster_nodes']+=1
            for ron in (False,True):
                p=[rng.choice(P)*rng.choice(P) for _ in range(n)]
                vals=[]
                for expr,dep in groups:vals.append(tag(expr,p,[vals[j] for j in dep],ron))
                assert vals[root]==tag(t,p,(),ron)
                s=cert(t,p,(),ron);cut=[v if i in s else 0 for i,v in enumerate(p)]
                assert tag(t,p,(),ron)==tag(t,cut,(),ron)
                cnt['full_tree_and_certificate_cases']+=1
# Exact small feature incidence; if a leaf is raw exact, later average/rounding
# is not replaced by a rounded surrogate.
for n in (2,3,4):
    for kind,ron in product(range(3),(False,True)):
        t=tree(list(range(n)),kind,rng)
        groups,root=partition(t,2)
        A=[[rng.choice(P) for _ in range(n)] for i in range(3)]
        B=[[rng.choice(P) for _ in range(n)] for j in range(3)]
        values=[]
        for expr,dep in groups:
            ks=leaves(expr);tables={}
            for holes in product(Q,repeat=len(dep)):
                count=[[set() for j in range(3)] for i in range(3)]
                for r in range(len(ks)+1):
                    for sub in combinations(ks,r):
                        for xx in product(P,repeat=r):
                            for yy in product(P,repeat=r):
                                raw=[0]*n
                                for k,x,y in zip(sub,xx,yy):raw[k]=x*y
                                v=tag(expr,raw,holes,ron)
                                aa=[i for i in range(3) if all(A[i][k]==x for k,x in zip(sub,xx))]
                                bb=[j for j in range(3) if all(B[j][k]==y for k,y in zip(sub,yy))]
                                for i,j in product(aa,bb):count[i][j].add(v)
                                cnt['literal_feature_indices']+=1
                for i,j in product(range(3),repeat=2):
                    raw=[a*b for a,b in zip(A[i],B[j])]
                    v=tag(expr,raw,holes,ron)
                    assert max(count[i][j])==v
                    s=cert(expr,raw,holes,ron)
                    assert tag(expr,[z if k in s else 0 for k,z in enumerate(raw)],holes,ron)==v
                    cnt['exact_transfer_cells']+=1
                    tables[(holes,i,j)]=v
            values.append(tables)
        for i,j in product(range(3),repeat=2):
            vals=[]
            for idx,(expr,dep) in enumerate(groups):vals.append(values[idx][(tuple(vals[k] for k in dep),i,j)])
            assert vals[root]==tag(t,[a*b for a,b in zip(A[i],B[j])],(),ron)
            cnt['exact_assembled_cells']+=1
print(json.dumps(dict(sorted(cnt.items())),indent=2))

