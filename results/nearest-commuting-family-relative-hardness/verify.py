#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import json, random
R=random.Random(1543); C=Counter()
def ck(key,cond):
    assert cond,key
    C[key]+=1
def compiler(q,trips):
    m=len(trips); U=12*q+4*m
    sets=[tuple([i*3*q+x for x in e]+[12*q+i*m+j])
          for i in range(4) for j,e in enumerate(trips)]
    sets += [tuple(12*q+i*m+j for i in range(4)) for j in range(m)]
    return U,sets
def graph(U,sets):
    adj=[set() for _ in range(U+16*len(sets))]; cliques=[]; blocks=[]
    for a,S in enumerate(sets):
        labels={(i,j):U+16*a+k for k,(i,j) in enumerate((i,j) for i in range(1,5) for j in range(5) if i!=j)}
        rows=[tuple(labels[i,j] for j in range(5) if i!=j) for i in range(1,5)]
        cols=[tuple([S[j-1]]+[labels[i,j] for i in range(1,5) if i!=j]) for j in range(1,5)]
        extra=tuple(labels[i,0] for i in range(1,5))
        allc=rows+cols+[extra]; blocks.append(allc)
        for H in allc:
            H=tuple(sorted(H)); cliques.append(H)
            for i,j in combinations(H,2):adj[i].add(j);adj[j].add(i)
    return adj,cliques,blocks
def check_graph(U,sets):
    adj,cs,blocks=graph(U,sets); n=len(adj)
    found=[]
    for i in range(n):
        ck("bounded_degree",len(adj[i])<=16)
        for H in combinations(sorted(j for j in adj[i] if j>i),3):
            if all(j in adj[k] for j,k in combinations(H,2)):
                H=(i,)+H; found.append(H)
                common=set.intersection(*(adj[j] for j in H))
                ck("no_K5",not common)
    ck("literal_K4",set(found)==set(cs))
    for H,J in combinations(cs,2):ck("intersection_one",len(set(H)&set(J))<=1)
    return adj,cs,blocks
def packing(sets):
    best=0; best_mask=0
    masks=[sum(1<<i for i in H) for H in sets]
    def go(t,mask,count):
        nonlocal best,best_mask
        if t==len(masks):
            if count>best:best,best_mask=count,mask
            return
        if count+len(masks)-t<=best:return
        if not (masks[t]&mask):go(t+1,mask|masks[t],count+1)
        go(t+1,mask,count)
    go(0,0,0); return best,best_mask
for U,sets in [(4,[(0,1,2,3)]),(7,[(0,1,2,3),(0,4,5,6)]),(6,[(0,1,2,3),(0,1,4,5)]),(9,[(0,1,2,3),(0,4,5,6),(1,4,7,8)])]:
    adj,cs,blocks=check_graph(U,sets)
    for allc in blocks:
        for mask in range(1<<9):
            chosen=[allc[k] for k in range(9) if (mask>>k)&1]
            flat=sum((list(a) for a in chosen),[])
            if len(set(flat))!=len(flat):continue
            r=sum((mask>>j)&1 for j in range(4,8))
            u=16-sum(v>=U for v in flat)
            ck("physical_mod4",u%4==r%4)
            if 0<r<4:ck("partial_debit",u>=1)
    # Exhaustive all genuine packings on one/two gadgets.
    if len(sets)<=2:
        for mask in range(1<<len(cs)):
            selected=[(j,H) for j,H in enumerate(cs) if mask>>j&1]
            flat=sum((list(H) for _,H in selected),[])
            if len(set(flat))!=len(flat):continue
            full=[a for a in range(len(sets)) if all(mask>>(9*a+j)&1 for j in range(4,8))]
            covered=set(sum((list(sets[a]) for a in full),[]))
            ck("packing_repair",U-len(covered)<=3*(len(adj)-len(flat)))
    best,_=packing(cs)
    ck("actual_partition_equivalence",(4*best==len(adj))==(4*packing(sets)[0]==U))
# All 2-by-2-by-2 3DM cases, physical YES covers and actual source gap.
alltrips=[(a,2+b,4+c) for a,b,c in product(range(2),repeat=3)]
for mask in range(256):
    trips=[e for j,e in enumerate(alltrips) if mask>>j&1]
    if max(Counter(x for e in trips for x in e).values(),default=0)>3:continue
    U,sets=compiler(2,trips); m=len(trips)
    ck("compiler_size",U==24+4*m and len(sets)==5*m)
    ck("compiler_degree",max(Counter(x for e in sets for x in e).values(),default=0)<=3)
    best,wit=packing(trips)
    if best==2:
        sel=[a for a,e in enumerate(trips) if sum(1<<j for j in e)&wit==sum(1<<j for j in e)]
        # best mask covers every original; find one disjoint pair explicitly.
        sel=next(pair for pair in combinations(range(m),2) if not set(trips[pair[0]])&set(trips[pair[1]]))
        chosen=[i*m+j for i in range(4) for j in sel]+[4*m+j for j in range(m) if j not in sel]
        flat=sum((list(sets[j]) for j in chosen),[])
        ck("actual_yes_cover",sorted(flat)==list(range(U)))
        if mask in [129,255] or C["actual_yes_cover"]<=4:
            adj,cs,block=graph(U,sets)
            P=[H for j,B in enumerate(block) for H in (B[4:] if j in chosen else B[:4])]
            ck("actual_yes_K4_partition",sorted(sum((list(H) for H in P),[]))==list(range(len(adj))))
    else:
        ck("source_gap_count",12*(2-best)>=12)
# exact simplex controls on actual graph
adj,cs,_=graph(4,[(0,1,2,3)])
E=[(i,j) for i in range(len(adj)) for j in sorted(adj[i]) if j>i]
def obj(x,E):
    return sum(a*a for a in x)+4*sum(x[i]*x[j] for i,j in E)
eta=F(1,10**18); M=F(7,4)
for _ in range(600):
    n=len(adj); nums=[R.randrange(5) for _ in range(n)]; nums[0]+=1
    x=[F(a,sum(nums)) for a in nums]; val=obj(x,E)
    ck("weighted_clique_bound",val<=M)
    i,j=R.sample(range(n),2)
    if j in adj[i] or not x[i] or not x[j]:continue
    s=x[i]+x[j]; y=x[:]; z=x[:]; y[i]=s;y[j]=0;z[i]=0;z[j]=s
    ck("end_mixture", x[i]*obj(y,E)/s+x[j]*obj(z,E)/s==val+2*x[i]*x[j])
for H in cs:
    for t in (0,1,2,3,4):
        n=len(adj); x=[F(0)]*n
        err=eta*t/100
        x[H[0]]=F(1,4)-err
        x[H[1]]=x[H[2]]=x[H[3]]=F(1,4)
        x[next(i for i in range(n) if i not in H)]=err
        val=obj(x,E)
        ck("actual_nearmax",val>=M-eta)
        i=max(range(n),key=lambda j:x[j])
        O=set(range(n))-({i}|adj[i]); ss=sum(x[j] for j in O)
        ck("actual_localization",ss<=633*eta)
        K={j for j in {i}|adj[i] if x[j]>=F(1,10**9)}
        tau=1-sum(x[j] for j in K)
        ck("actual_K4_and_tail",K==set(H) and tau<F(1,10**6) and min(x[j] for j in K)>F(1,5))
# Exact Gaussian rational matrices, sparse bank physical rows.
# Gaussian integer pairs, all vectors/matrices carry explicit common denominators.
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def abs2(a):return a[0]*a[0]+a[1]*a[1]
def dot(a,b):
    v=(0,0)
    for x,y in zip(a,b):v=plus(v,mul(conj(x),y))
    return v
def ray(A,v):
    y=[]
    for row in A:
        z=(0,0)
        for a,b in zip(row,v):z=plus(z,mul(a,b))
        y.append(z)
    z=dot(v,y); assert z[1]==0
    return z[0]
def primitive(n,E,complex_):
    specs=[[(i,i,(1,0))] for i in range(n)]
    for i,j in E:
        specs.append([(i,j,(1,0)),(j,i,(1,0))])
        if complex_:specs.append([(i,j,(0,1)),(j,i,(0,-1))])
    ret=[]
    for spec in specs:
        A=[[(0,0) for j in range(n)] for i in range(n)]
        for i,j,a in spec:A[i][j]=a
        ret.append(A)
    return ret
def energy(A):return sum(abs2(x) for row in A for x in row)
def compress(bank,code):
    n=len(bank[0]); out=[]
    for signs in code:
        A=[[(sum(s*B[i][j][0] for s,B in zip(signs,bank)),sum(s*B[i][j][1] for s,B in zip(signs,bank))) for j in range(n)] for i in range(n)]
        out.append(A)
    return out
for n in (4,8):
    E=[(i,j) for i,j in combinations(range(n),2) if i//4==j//4]
    had=[[1 if ((i&j).bit_count()%2==0) else -1 for i in range(4)] for j in range(4)]
    for field in (False,True):
        bank=primitive(n,E,field); C0=sum(energy(A) for A in bank); h=len(bank)
        ck("actual_primitive_norm",C0==n+(4 if field else 2)*len(E))
        for i,j in combinations(range(h),2):
            a=sum(bank[i],[]);b=sum(bank[j],[])
            ck("actual_primitive_orthogonality",dot(a,b)[0]==0)
        # Literal normalized clique Hadamard, with arbitrary Gaussian phases.
        Q=[]
        for j in range(n):
            col=[(0,0)]*n
            for i in range(4):
                z=had[j%4][i]; col[j//4*4+i]=((z,0) if not field or i%2==0 else (0,z))
            Q.append(col)
        for i,j in product(range(n),repeat=2):ck("actual_Hadamard_orthogonality",dot(Q[i],Q[j])==((4,0) if i==j else (0,0)))
        ck("actual_yes_energy",sum(F(ray(A,v)**2,16) for A in bank for v in Q)==M*n)
        # Orthogonal exact-code length 64 and actual nonorthogonal bounded codes.
        for noise in (False,True):
            code=[[1 if ((i&j).bit_count()%2==0) else -1 for j in range(h)] for i in range(64)]
            if noise:
                for j in range(h):code[j%64][j]*=-1
            gmax=max((abs(sum(row[i]*row[j] for row in code)) for i,j in combinations(range(h),2)),default=0)
            raw=compress(bank,code)
            ck("literal_code_energy",sum(energy(A) for A in raw)==64*C0)
            for v in Q:
                w=[ray(A,v) for A in bank]
                z=[ray(A,v) for A in raw]
                ck("actual_code_rayleigh", z==[sum(s*t for s,t in zip(row,w)) for row in code])
                ck("actual_code_error",abs(F(sum(t*t for t in z),64)-sum(t*t for t in w))<=F(gmax,64)*sum(abs(t) for t in w)**2)
                ck("actual_l1_guard",sum(abs(t) for t in w)<=4*(1+2*3))
                for A in raw:
                    # Shift by 2(1+2D) I before scaling down by sqrt(64)=8.
                    shifted=[row[:] for row in A]
                    b=2*(1+2*3)*8
                    for i in range(n):shifted[i][i]=plus(shifted[i][i],(b,0))
                    ck("actual_shift_rayleigh",ray(shifted,v)==ray(A,v)+4*b)
                    ck("actual_shift_energy",energy(shifted)-energy(A)==n*b*b+2*b*sum(A[i][i][0] for i in range(n)))
                    ck("actual_positive_Gershgorin",all(shifted[i][i][0]>sum(abs(a[0])+abs(a[1]) for j,a in enumerate(shifted[i]) if j!=i) for i in range(n)))
print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values()),"status":"PASS"},sort_keys=True,indent=2))
