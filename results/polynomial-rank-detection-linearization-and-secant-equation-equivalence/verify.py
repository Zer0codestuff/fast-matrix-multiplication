#!/usr/bin/env python3
import itertools, random, json
from functools import lru_cache

rng=random.Random(24114344)
counts={}
def ck(name,test,n=1):
    if not test: raise AssertionError(name)
    counts[name]=counts.get(name,0)+n
@lru_cache(None)
def mons(n,d):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in mons(n-1,d-i))
def mulmon(x,e,p):
    r=1
    for y,k in zip(x,e): r=r*pow(y,k,p)%p
    return r
def rank(A,p):
    if not A: return 0
    A=[[x%p for x in a] for a in A]; n=len(A[0]); k=0
    for j in range(n):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[k]=A[k],A[i]; inv=pow(A[k][j],-1,p)
        A[k][j:]=[(z*inv)%p for z in A[k][j:]]
        for i in range(k+1,len(A)):
            if A[i][j]:
                c=A[i][j]; A[i][j:]=[(z-c*w)%p for z,w in zip(A[i][j:],A[k][j:])]
        k+=1
        if k==len(A): break
    return k
def mm(A,B,p):
    if not A: return []
    BT=list(zip(*B)); return [[sum(x*y for x,y in zip(a,b))%p for b in BT] for a in A]
def tr(A): return [list(z) for z in zip(*A)] if A else []
def km(x,d,p):
    if not d: return []
    n=len(x); E=mons(n,d); idx={a:j for j,a in enumerate(E)}; out=[]
    for a in mons(n,d-1):
        for i in range(n):
            for j in range(i+1,n):
                u=list(a); u[j]+=1; w=list(a); w[i]+=1
                row=[0]*len(E); row[idx[tuple(u)]]=x[i]%p; row[idx[tuple(w)]]=-x[j]%p; out.append(row)
    return out
def block_diag(K,c,s):
    result=[]
    for j in range(c):
        for row in K:
            out=[0]*(s*c); out[j*s:(j+1)*s]=row; result.append(out)
    return result

def poly_matrix(n,d,P,Q,p):
    return [[[rng.randrange(p) for _ in mons(n,d)] for j in range(Q)] for i in range(P)]
def eval_poly(M,x,d,p):
    v=[mulmon(x,e,p) for e in mons(len(x),d)]
    return [[sum(a*b for a,b in zip(w,v))%p for w in row] for row in M]
def alloc(n,d,a,b):
    ia={e:i for i,e in enumerate(mons(n,a))}; ib={e:i for i,e in enumerate(mons(n,b))}; res=[]
    for e in mons(n,d):
        i=next(j for j,z in enumerate(e) if z); g=list(e); g[i]-=1
        u=[]; left=a
        for z in g: z0=min(z,left); u.append(z0); left-=z0
        w=[z-y for z,y in zip(g,u)]
        ck('literal_allocation',sum(u)==a and sum(w)==b and all(u[j]+w[j]+(j==i)==e[j] for j in range(n)))
        res.append((i,ia[tuple(u)],ib[tuple(w)]))
    return res

def pencil(M,x,d,a,p,check=True):
    n=len(x); P=len(M); Q=len(M[0]); b=d-1-a; sa=len(mons(n,a)); sb=len(mons(n,b));
    aa=alloc(n,d,a,b); C=[[0]*(Q*sb) for _ in range(P*sa)]
    for i in range(P):
        for j in range(Q):
            for coeff,(k,s,t) in zip(M[i][j],aa): C[i*sa+s][j*sb+t]=(C[i*sa+s][j*sb+t]+coeff*x[k])%p
    va=[mulmon(x,e,p) for e in mons(n,a)]; vb=[mulmon(x,e,p) for e in mons(n,b)]
    A=block_diag(km(x,a,p),P,sa); B=block_diag(km(x,b,p),Q,sb)
    if check:
        W=eval_poly(M,x,d,p)
        for i in range(P):
            for j in range(Q):
                z=sum(va[s]*C[i*sa+s][j*sb+t]*vb[t] for s in range(sa) for t in range(sb))%p
                ck('compressed_core_cells',z==W[i][j])
    L=[C[i]+[row[i] for row in A] for i in range(P*sa)] + [row+[0]*len(A) for row in B]
    shift=P*(sa-1)+Q*(sb-1)
    return L,shift

# Actual nonzero projective points, incl. all small-field zero-coordinate patterns.
for p in (2,3,5,101):
    for n in (1,2,3,4):
        xs=list(itertools.product(range(p),repeat=n)) if p**n<=81 else [tuple(rng.randrange(p) for _ in range(n)) for _ in range(18)]+[tuple(int(i==j) for i in range(n)) for j in range(n)]
        for x in xs:
            for d in range(4):
                s=len(mons(n,d)); K=km(x,d,p); v=[mulmon(x,e,p) for e in mons(n,d)]
                ck('monomial_kernel_cells',all(sum(a*b for a,b in zip(row,v))%p==0 for row in K),len(K))
                ck('monomial_kernel_rank',rank(K,p)==(s-1 if any(x) else 0))
                if any(x): ck('projective_nonzero',any(v))
# Full exact saddle tests, every degree split, arbitrary rectangular coefficient banks.
for p in (2,3,5,101):
    for n,d in ((1,4),(2,1),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4),(3,5),(4,3)):
        for P,Q in ((1,1),(2,3)):
            M=poly_matrix(n,d,P,Q,p)
            xs=[tuple(0 for _ in range(n)),tuple(int(i==j) for i in range(n) for j in [])] if False else [tuple(0 for _ in range(n))]+[tuple(int(i==j) for i in range(n)) for j in range(n)]+[tuple(rng.randrange(p) for _ in range(n)) for _ in range(2)]
            for x in xs:
                R=rank(eval_poly(M,x,d,p),p)
                for a in range(d):
                    L,c=pencil(M,x,d,a,p)
                    ck('saddle_exact_rank',rank(L,p)==(R+c if any(x) else 0))
                    ck('zero_pencil' if not any(x) else 'nonzero_saddle',any(x) or not any(any(row) for row in L))
# Ensure zero matrices and deliberately deficient rectangular M are handled.
for p in (2,5):
  for n,d in ((3,2),(3,3),(2,5)):
    M=poly_matrix(n,d,2,2,p); M[1]=[list(row) for row in M[0]]
    for x in ((1,)*(n),tuple(1 if i==n-1 else 0 for i in range(n))):
      for a in range(d):
        L,c=pencil(M,x,d,a,p); R=rank(eval_poly(M,x,d,p),p)
        ck('deficient_matrix_saddle',R<=1 and rank(L,p)==c+R)

# Layered ABPs: direct source/sink edge products and the actual guarded linear pencil.
def abp_test(p,n,d,P,Q,ws):
    widths=[Q]+ws+[P]
    edges=[[[[rng.randrange(p) for _ in range(n)] for _ in range(widths[i])] for _ in range(widths[i+1])] for i in range(d)]
    offsets=[0]
    for w in ws: offsets.append(offsets[-1]+w)
    m=offsets[-1]; g=min(P,Q); c=m+g
    for x in [tuple(0 for _ in range(n))]+[tuple(int(i==j) for i in range(n)) for j in range(n)]+[tuple(rng.randrange(p) for _ in range(n)) for _ in range(5)]:
        vals=[[[sum(z*y for z,y in zip(a,x))%p for a in row] for row in E] for E in edges]
        M=vals[0]
        for V in vals[1:]: M=mm(V,M,p)
        A=[[0]*m for _ in range(m)]; B=[[0]*Q for _ in range(m)]; C=[[0]*m for _ in range(P)]
        for i in range(ws[0]): B[i]=vals[0][i][:]
        for layer in range(1,len(ws)):
            for i in range(ws[layer]):
                for j in range(ws[layer-1]): A[offsets[layer]+i][offsets[layer-1]+j]=vals[layer][i][j]
        for i in range(P):
            for j in range(ws[-1]): C[i][offsets[-2]+j]=vals[-1][i][j]
        t=x[0]%p
        L0=[[(int(i==j)*t-A[i][j])%p for j in range(m)]+B[i] for i in range(m)] + [[(-z)%p for z in row]+[0]*Q for row in C]
        G=[row+[0]*g for row in L0]+[[0]*(m+Q)+[t*int(i==j) for j in range(g)] for i in range(g)]
        q=rank(G,p); R=rank(M,p)
        if t:
            ck('ABP_guard_active_rank',q==c+R)
            cur=B; out=[[0]*Q for _ in range(P)]
            for k in range(d-1):
                Z=mm(C,cur,p); factor=pow(pow(t,-1,p),k+1,p)
                for i in range(P):
                    for j in range(Q): out[i][j]=(out[i][j]+factor*Z[i][j])%p
                cur=mm(A,cur,p)
            f=pow(pow(t,-1,p),d-1,p)
            ck('ABP_actual_resolvent_cells',out==[[z*f%p for z in row] for row in M],P*Q)
        else: ck('ABP_guard_exception_sound',q<=c)
for p in (2,3,5,101):
    for d in (2,3,4,5):
        for P,Q in ((1,1),(2,3),(3,2)):
            abp_test(p,3,d,P,Q,[rng.randrange(1,4) for _ in range(d-1)])

# Actual generic-rank readout for small third-order tensors: homogeneous degree-2
# flattening given by outer square of a rank-1/2 ordinary matricization.
for p in (2,3,5):
  n=2; d=2; Q0=4; P0=2; N=P0*Q0
  # use diagonal square of one input-side flattening: M_{(i1,i2),(j1,j2)}=T_i1,j1 T_i2,j2.
  E=mons(N,d); index={e:k for k,e in enumerate(E)}
  M=[[[0]*len(E) for _ in range(Q0*Q0)] for _ in range(P0*P0)]
  for i1,i2 in itertools.product(range(P0),repeat=2):
    for j1,j2 in itertools.product(range(Q0),repeat=2):
        e=[0]*N; e[i1*Q0+j1]+=1; e[i2*Q0+j2]+=1; M[i1*P0+i2][j1*Q0+j2][index[tuple(e)]]=1
  xs=[[0]*N]
  for r in (1,2):
    for _ in range(4):
        z=[0]*N
        for t in range(r):
            a=[rng.randrange(p) for _ in range(2)]; b=[rng.randrange(p) for _ in range(2)]; c=[rng.randrange(p) for _ in range(2)]
            z=[(v+a[i]*b[j]*c[k])%p for v,(i,j,k) in zip(z,itertools.product(range(2),repeat=3))]
        xs.append(z)
  xs += [[1,0,0,0,0,0,0,1],[0,1,0,0,0,0,0,0]]
  for x in xs:
    r0=rank([x[:4],x[4:]],p); old=rank(eval_poly(M,x,d,p),p)
    ck('tensor_matrix_square_rank',old==r0*r0)
    L,c=pencil(M,tuple(x),d,0,p,False); got=rank(L,p)
    ck('tensor_gadget_readout',max(0,got-c)==old)

# Diagonal separating equations for ordinary matrices demonstrate the nested
# soundness/readout ledger, including charts where t vanishes.
for p in (2,3,5):
    for t,b,c,d in itertools.product(range(p),repeat=4):
        R=rank([[t,b],[c,d]],p)
        p0=t; p1=(t*d-b*c)%p
        diag_rank=int(bool(p0))+int(bool(p1))
        ck('separator_soundness',diag_rank<=R)
        # If both leading principal minors are nonzero, they certify full rank.
        if p0 and p1: ck('separator_generic_example',R==2)
        if t and not p1: ck('separator_rank_one_chart',R==1)
print(json.dumps({'title':'projective rank linearization and rank-detection equivalence exact controls','checks':dict(sorted(counts.items())),'total':sum(counts.values())},indent=2,sort_keys=True))
