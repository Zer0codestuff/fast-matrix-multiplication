#!/usr/bin/env python3
"""Exact finite controls for physical pivot/type-star maps and cut schedules."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations,permutations,product
from math import factorial,lcm,prod
import random,json
cnt=Counter()
def ck(v,n):
    assert v,n
    cnt[n]+=1

def rref(A,p):
    A=[list(map(lambda x:x%p,r)) for r in A]
    rows=len(A);cols=len(A[0]) if rows else 0
    piv=[];k=0
    for j in range(cols):
        i=next((i for i in range(k,rows) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i]
        z=pow(A[k][j],-1,p);A[k]=[(z*x)%p for x in A[k]]
        for i in range(rows):
            if i==k:continue
            z=A[i][j]
            if z:A[i]=[(x-z*y)%p for x,y in zip(A[i],A[k])]
        piv.append(j);k+=1
        if k==rows:break
    return A,piv

def inv(A,p):
    n=len(A)
    W=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    R,piv=rref(W,p)
    ck(piv==list(range(n)),"actual_vandermonde_invertible")
    return [r[n:] for r in R]

def pivot_cases():
    rng=random.Random(124858)
    cases=[]
    for p in (2,3,5,101):
        for d in (3,4,5):
            for _ in range(10):
                dims=[rng.randint(2,4) for j in range(d)]
                for center in range(d):
                    opp=[dims[j] for j in range(d) if j!=center]
                    N=prod(opp);r=dims[center]
                    # choose sparse actual echelon slices, then mix their basis
                    pp=sorted(rng.sample(range(N),r))
                    C=[[int(j==v) if j in pp or j<v else rng.randrange(p) for j in range(N)] for v in pp]
                    A=[row[:] for row in C]
                    for _ in range(2*r):
                        a,b=rng.sample(range(r),2);z=rng.randrange(p)
                        A[a]=[(x+z*y)%p for x,y in zip(A[a],A[b])]
                    E,piv=rref(A,p);ck(piv==pp,"physical_pivot_positions")
                    tuples=list(product(*(range(n) for n in opp)))
                    lead=[]
                    for i,row in enumerate(E):
                        target=pp[i]
                        # Calculate the physical mixed-radix weights independently.
                        def weight(t):return sum(v*prod(opp[j+1:]) for j,v in enumerate(t))
                        for j,z in enumerate(row):
                            if not z:continue
                            power=weight(tuples[j])-weight(tuples[target])
                            ck(power>=0,"actual_torus_nonnegative_exponent")
                            if power==0:lead.append((i,tuples[j],z))
                    ck(lead==[(i,tuples[v],1) for i,v in enumerate(pp)],"literal_independent_label_tensor")
                    cases.append((p,d,center,N,r))
    return cases

def multinomial(nums):
    return factorial(sum(nums))//prod(factorial(x) for x in nums)
def type_words(P,k):
    n=len(P);a=k//n
    assert a*n==k
    # low sizes in the exact fixture; generate actual multiset word labels.
    return sorted(set(permutations([i for i in range(n) for _ in range(a)])))

def rect(P,k,p):
    ell=len(P[0]); n=len(P);assert k%n==0
    # label each physical prefix by the actual opposite coordinate words.
    full={tuple(tuple(P[e][j] for e in w) for j in range(ell)) for w in type_words(P,k)}
    ck(len(full)==multinomial([k//n]*n),"literal_joint_type_size")
    allowed=[{z[:j] for z in full} for j in range(ell+1)]
    children=[];Rs=[]
    for j in range(ell):
        ch=defaultdict(set)
        for z in allowed[j+1]:ch[z[:j]].add(z[j])
        # independent factorial formula from marginal counts.
        parent=Counter(e[:j] for e in P);pairs=Counter(e[:j+1] for e in P)
        cprod=1
        for u,v in parent.items():
            nums=[k//n*c for q,c in pairs.items() if q[:-1]==u]
            ck(sum(nums)==k//n*v,"prescribed_marginal_counts")
            cprod*=multinomial(nums)
        for u in allowed[j]:
            ck(len(ch[u])==cprod,"exact_conditional_child_count")
            ck(all(u+(x,) in allowed[j+1] for x in ch[u]),"all_children_complete")
        children.append({u:sorted(s) for u,s in ch.items()});Rs.append(cprod)
    ck(prod(Rs)==len(full),"actual_rectangularized_center_size")
    ck(all(R<=60 for R in Rs),"fixture_matrix_size")
    # Explicit physical tensor dictionary, center coordinate = prefix + standardized suffix.
    # After each step compute its actual block contractions on both affected legs.
    T={(z,z):1 for z in full}
    for j in range(ell-1,-1,-1):
        R=Rs[j]
        words=sorted({z[j] for z in allowed[j+1]});assert len(words)<p
        labels={x:i+1 for i,x in enumerate(words)}
        L={x:[pow(labels[x],r,p) for r in range(R)] for x in words}
        result=defaultdict(int)
        suffixes=list(product(*(range(Rs[t]) for t in range(j+1,ell))))
        # Distinct earlier prefixes share the same L but have a separate center inverse.
        solutions={}
        for u,cs in children[j].items():
            M=[[L[x][r] for x in cs] for r in range(R)]
            Mi=inv(M,p)
            # inverse transpose maps old center child to new child
            D=[[Mi[q][r] for q in range(R)] for r in range(R)]
            for a in range(R):
                for b in range(R):
                    val=sum(D[a][q]*M[b][q] for q in range(R))%p
                    ck(val==(a==b),"actual_shared_map_center_inverse_cell")
            solutions[u]=(cs,D)
            for x in cs:
                ck(len(L[x])==R,"literal_global_map_column")
        for (center,opp),coef in T.items():
            prefix=center[:j];x=center[j];tail=center[j+1:]
            ck(opp[:j]==prefix and opp[j]==x and opp[j+1:]==tail,"actual_prior_tensor_incidence")
            cs,D=solutions[prefix];q=cs.index(x)
            for a in range(R):
                for b in range(R):
                    v=(coef*D[a][q]*L[x][b])%p
                    if v:
                        akey=(prefix+(a,)+tail,prefix+(b,)+tail)
                        result[akey]=(result[akey]+v)%p
                        cnt["actual_nonzero_contraction_addends"]+=1
        T={t:c for t,c in result.items() if c}
        expected={(u+(i,)+s,u+(i,)+s):1 for u in allowed[j] for i in range(R) for s in suffixes}
        ck(T==expected,"literal_tensor_after_backward_step")
        ck(len(T)==len(full),"physical_center_independence_preserved")
        for e,v in T.items():ck(v==1 and e[0]==e[1],"physical_standardized_tensor_term")
    ck(len(T)==prod(Rs) and all(0<=x<r for (z,w) in T for x,r in zip(z,Rs)),"complete_star_actual")
    return {"P":list(P),"k":k,"p":p,"star_widths":Rs,"terms":len(full)}

def rect_cases():
    # Deliberately overlapping prefixes and irregular conditional counts.
    Pset=[
       ((0,0),(0,1),(1,0)),
       ((0,0),(0,1),(1,1),(2,0)),
       ((0,0),(0,1),(0,2),(1,0),(1,1)),
       ((0,0,0),(0,0,1),(0,1,1),(1,0,0)),
       ((0,0,0),(0,1,0),(1,0,1),(1,1,0),(1,1,1)),
       ((0,0,0,0),(0,0,1,0),(0,1,1,1),(1,0,0,0),(1,0,0,1)),
       ((0,0,0,0),(0,0,0,1),(1,0,0,1)),
       ((0,0,0),(0,1,1),(1,0,1)),
       ((0,0,0),(1,0,0)),
       ((0,0,0,0),(1,1,0,1))]
    cases=[]
    for P in Pset:
        for j in range(len(P[0])):
            Q=tuple(tuple(v[(t+j)%len(v)] for t in range(len(v))) for v in P)
            cases.append(rect(Q,len(Q),1009))
            if len(Q)<=3:cases.append(rect(Q,2*len(Q),1009))
    return cases

def det3(A):
    a,b,c=A
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def opt3(ineq,maximize=False):
    # constraints v dot x <= b; bounded test polytope in 3 variables.
    vals=[]
    for I in combinations(ineq,3):
        A=[list(v) for v,b in I];B=[b for v,b in I];D=det3(A)
        if not D:continue
        z=[]
        for j in range(3):
            M=[u[:] for u in A]
            for i in range(3):M[i][j]=B[i]
            z.append(F(det3(M),D))
        if all(sum(a*x for a,x in zip(v,z))<=b for v,b in ineq):
            vals.append(z[2]);cnt["actual_feasible_lp_vertices"]+=1
    assert vals
    return max(vals) if maximize else min(vals)

# Price coordinates x=theta_AB, y=theta_AC, z=2-x-y.
EDGES=((0,1),(0,2),(1,2))
def edge(i,j):return EDGES.index(tuple(sorted((i,j))))
def pcoeff(a,order,i):
    rank={e:j for j,e in enumerate(order)}
    js=sorted((j for j in range(3) if j!=i),key=lambda j:rank[edge(i,j)])
    rem=a[i];v=[0]*3
    for j in js:
        w=min(a[j],rem);rem-=w;v[edge(i,j)]=w
    ck(rem==0,"actual_star_capacity_fill")
    return v
def price_opt(a):
    # Substitute z=2-x-y: vector u of x,y,z coefficients <= b gives
    # (u0-u2,u1-u2) dot (x,y) <= b-2u2.
    base=[((-1,0,0),0),((1,0,0),1),((0,-1,0),0),((0,1,0),1),
          ((1,1,0),2),((-1,-1,0),-1),((0,0,-1),0),((0,0,1),max(a))]
    vals=[]
    for order in permutations(range(3)):
        I=list(base)
        for e,f in zip(order,order[1:]):
            u=[0]*3;u[e]=1;u[f]=-1
            I.append(((u[0]-u[2],u[1]-u[2],0),-2*u[2]))
        for i in range(3):
            u=pcoeff(a,order,i)
            I.append(((u[0]-u[2],u[1]-u[2],-1),-2*u[2]))
        vals.append(opt3(I))
    return min(vals)
def formula(a):
    x,y,z=sorted(a,reverse=True)
    return F(y*z,2*y+z-x) if y else F(0)
def triple_shapes():
    # independent all-region LP with exact vertices, including degenerate faces.
    out=[]
    for a in range(1,9):
        for b in range(1,a+1):
            for c in range(max(0,a-b),b+1):
                f=formula((a,b,c))
                ck(price_opt((a,b,c))==f,"exact_three_cut_lp_closed_form")
                # actual exhibited optimizer and all star split costs
                t=F(b+c-a,2*b+c-a);w=(t,1-t,F(1))
                for i in range(3):
                    v=pcoeff((a,b,c),(0,1,2),i)
                    ck(sum(x*y for x,y in zip(v,w))<=f,"explicit_three_price_optimizer")
                out.append((a,b,c,str(f)))
    return out

def schedule_opt(a,S):
    # Column i = local log dimensions of actual extracted star i.
    L=[]
    for i in range(3):
        row=[0]*3;row[i]=a[i]
        for j,s in S[i].items():row[j]=s
        L.append(row)
    base=[((-1,0,0),0),((0,-1,0),0),((1,1,0),1),((0,0,-1),0),((0,0,1),max(a))]
    P=list(base)
    for j in range(3):
        u=[L[i][j] for i in range(3)]
        P.append(((u[2]-u[0],u[2]-u[1],1),u[2]))
    D=list(base)
    for i in range(3):
        u=L[i];D.append(((u[0]-u[2],u[1]-u[2],-1),-u[2]))
    q=opt3(P,maximize=True);z=opt3(D)
    ck(q==z,"actual_schedule_primal_dual")
    ck(q>=formula(a),"actual_schedule_shape_guarantee")
    return q
def schedule_cases():
    out=[]
    for a in ((1,1,1),(2,2,1),(2,2,2),(3,2,1),(3,2,2),(4,3,2),(4,4,3)):
        S_choices=[]
        for i in range(3):
            j,k=[v for v in range(3) if v!=i]
            S_choices.append([{j:s,k:a[i]-s} for s in range(max(0,a[i]-a[k]),min(a[j],a[i])+1)])
        for S in product(*S_choices):out.append((a,str(schedule_opt(a,S))))
    return out

def cuts(d):
    return [frozenset([0]+[j for j in range(1,d) if mask>>(j-1)&1]) for mask in range(2**(d-1)-1)]
def feasible(a,U):
    return all(a[i]<=sum(a[j] for j in U if j!=i) for i in U)
def fill(a,w,i,C):
    d=len(a);cost={j:sum(v for v,z in zip(w,C) if (i in z)!=(j in z)) for j in range(d) if j!=i}
    rem=a[i];z=0;s={}
    for j in sorted(cost,key=lambda j:(cost[j],j)):
        s[j]=min(rem,a[j]);rem-=s[j];z+=cost[j]*s[j]
    ck(rem==0,"actual_all_order_fill_feasible")
    ck(sum(s.values())==a[i] and all(0<=v<=a[j] for j,v in s.items()),"all_order_star_caps")
    return z,s
def zero_cases():
    rng=random.Random(71693);n=0
    for d in (4,5,6):
        C=cuts(d);U=set(range(d))
        for _ in range(24):
            a=tuple(rng.randint(0,7) for i in range(d))
            if not feasible(a,U):continue
            possible=any(feasible(a,c) and feasible(a,U-c) for c in C)
            for j,c in enumerate(C):
                w=[int(h==j) for h in range(len(C))]
                p=[fill(a,w,i,C)[0] for i in U]
                ck(max(p)==0 if feasible(a,c) and feasible(a,U-c) else max(p)>0,"actual_cut_zero_criterion")
            for _ in range(20):
                chosen=rng.sample(range(len(C)),rng.randint(1,min(4,len(C))))
                w=[F(1,len(chosen)) if j in chosen else F(0) for j in range(len(C))]
                p=[fill(a,w,i,C)[0] for i in U]
                if not max(p):
                    ck(possible,"zero_weight_classes_supply_split")
            n+=1
    return n

def sparse_rank(rows,p=101):
    pivot={}
    for row in rows:
        a={j:v%p for j,v in row.items() if v%p}
        while a:
            j=min(a)
            if j not in pivot:
                t=pow(a[j],-1,p);pivot[j]={k:v*t%p for k,v in a.items()};break
            c=a[j]
            for k,v in pivot[j].items():
                z=(a.get(k,0)-c*v)%p
                if z:a[k]=z
                elif k in a:del a[k]
    return len(pivot)
def fr(T,C,d):
    other=[j for j in range(d) if j not in C]
    C=sorted(C);rows=defaultdict(dict)
    for x,v in T.items():
        a=tuple(x[j] for j in C);b=tuple(x[j] for j in other)
        rows[a][b]=v
    return sparse_rank(rows.values())
def star(i,width,d):
    js=sorted(width);T={}
    for z in product(*(range(width[j]) for j in js)):
        out=[0]*d;idx=0
        for j,v in zip(js,z):out[j]=v;idx=idx*width[j]+v
        out[i]=idx;T[tuple(out)]=1
    dim=[width.get(j,prod(width.values())) for j in range(d)]
    return T,dim
def combine(Ts,Ds):
    d=len(Ds[0]);off=[0]*d;R={}
    for T,D in zip(Ts,Ds):
        for x,v in T.items():
            y=tuple(a+b for a,b in zip(x,off))
            ck(y not in R,"literal_disjoint_star_support");R[y]=v
        off=[a+b for a,b in zip(off,D)]
    return R,off
def witness_cases():
    out=[]
    for a in ((1,1,1),(2,2,1),(2,1,1),(2,2,2),(3,2,2),(3,2,1),(1,1,1,1),(3,2,1,1),(4,2,2,1),(3,2,2,2,1)):
        d=len(a);C=cuts(d)
        if d==3:
            A,B,C0=a;t=F(B+C0-A,2*B+C0-A)
            # cuts() d3 = {0},{0,1},{0,2}, singleton complements B,C.
            w=[F(0),1-t,t]
        else:
            w=[F(1,len(C))]*len(C)
        Ts=[];Ds=[];Fs=[]
        for i in range(d):
            val,s=fill(a,w,i,C);width={j:2**k for j,k in s.items()}
            T,D=star(i,width,d);Ts.append(T);Ds.append(D)
            Fs.append([])
            for c in C:
                f=fr(T,c,d);want=prod(v for j,v in width.items() if (i in c)!=(j in c))
                ck(f==want,"actual_star_cut_flattening_rank");Fs[-1].append(f)
        G,D=combine(Ts,Ds)
        for j in range(d):
            ck(fr(G,{j},d)==D[j] and D[j]>=2**a[j],"literal_full_direct_sum_local_rank")
        # Actual block cut ranks add under blockwise two-power decomposition.
        q=lcm(*(x.denominator for x in w));t=[int(x*q) for x in w]
        for i,j in product(range(d),repeat=2):
            f=[a*b for a,b in zip(Fs[i],Fs[j])]
            ck(min(f)**q<=prod(x**y for x,y in zip(f,t)),"exact_weighted_cut_geomean")
        out.append({"a":a,"dimensions":D,"terms":len(G),"cuts":len(C)})
    return out
if __name__=="__main__":
    data={"pivot_cases":len(pivot_cases()),"physical_rectangularizations":rect_cases(),
          "three_shape_lp_cases":triple_shapes(),"physical_schedule_lp_cases":schedule_cases(),
          "all_order_zero_cases":zero_cases(),"explicit_witnesses":witness_cases()}
    data["checks"]=dict(sorted(cnt.items()));data["total_checks"]=sum(cnt.values())
    print(json.dumps(data,sort_keys=True,indent=2))
