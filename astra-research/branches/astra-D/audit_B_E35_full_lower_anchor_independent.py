"""Independent native ray inventory + exact term replay of B's external-anchor E35 mask."""
from pathlib import Path
from fractions import Fraction as F
import gzip,json,hashlib,time
from collections import Counter,defaultdict

def tape(p):
    def row(s):
        z=s.split(); k=0
        def pop():
            nonlocal k
            a=z[k];k+=1;return a
        w=F(int(pop()),int(pop()))
        legs=tuple({int(pop()):F(pop()) for _ in range(int(pop()))} for _ in range(3))
        assert k==len(z) and w and all(legs)
        return w,legs
    R=gzip.decompress(p.read_bytes())
    h,*lines=R.decode().splitlines(); fmt,*a=h.split()
    assert fmt=='FMMQ1'
    x,y,z,r=map(int,a)
    assert len(lines)==r
    return (x,y,z),list(map(row,lines)),hashlib.sha256(R).hexdigest()

def norm(q):
    i=min(q); a=q[i]
    return a,tuple(sorted((j,v/a) for j,v in q.items()))

def rankone(Q,n):
    i,j=divmod(min(Q),n)
    U=norm({u:v for k,v in Q.items() for u,w in [divmod(k,n)] if w==j})[1]
    V=norm({w:v for k,v in Q.items() for u,w in [divmod(k,n)] if u==i})[1]
    assert Q=={u*n+w:Q[i*n+j]*a*b for u,a in U for w,b in V}
    return U,V

def dot(V,U):
    v=dict(V)
    return sum(v.get(i,0)*b for i,b in U)

def inverse(M):
    n=len(M)
    X=[list(r)+[F(i==j) for j in range(n)] for i,r in enumerate(M)]
    det=F(1)
    for i in range(n):
        k=next(j for j in range(i,n) if X[j][i])
        if i!=k:X[i],X[k]=X[k],X[i];det=-det
        v=X[i][i];det*=v;X[i]=[x/v for x in X[i]]
        for j in range(n):
            if j!=i and (v:=X[j][i]):X[j]=[a-v*b for a,b in zip(X[j],X[i])]
    return det,[r[n:] for r in X]

def check(d,r):
    n=2*d+1;x=n-1; L=d-1
    B=Path('../astra-B'); E=Path('../astra-E')
    P=next(B.glob(f'{x}x{n}x{n}_m{r}_*-full-anchor-certificate.json'))
    D=json.loads(P.read_text())
    src=next(p for p in (B/D['source'],E/D['source']) if p.exists())
    rawtags=json.loads(src.with_name(src.name[:-7]+'-tags.json').read_text())
    tags=[(k,tuple(v),l) for k,v,l in rawtags]
    S,T,sha=tape(src); assert S==(x,n,n) and len(T)==len(tags)==len(set(tags))
    I={t:i for i,t in enumerate(tags)}
    def factor(t,a):
        return rankone(T[I[t]][1][a],S[(a+1)%3])
    e0=((0,F(1)),); eX=((x,F(1)),)
    g0=factor(('column',(0,1),2),1)[1]
    R=defaultdict(list)
    for i,(w,W) in enumerate(T):
        if all(j//n==x for j in W[1]):
            u,v=rankone(W[1],n);assert u==eX
            R[v].append(i)
    assert len(R)==n and all(len(v)>=d for v in R.values())
    _,_=inverse([[dict(v).get(i,F(0)) for i in range(n)]for v in R])
    assert [v for v in R if dot(v,e0)]==[g0]
    assert set(R[g0])=={I['column',(0,i),2] for i in range(1,d+1)}
    G=[[[F(v) for v in row] for row in D[k]] for k in ('short_basis_G0','inner_basis_G1','long_basis_G2')]
    rev=[inverse(A) for A in G];assert [a for a,_ in rev]==list(map(F,D['basis_det']))
    J=[A for _,A in rev]
    cols=list(zip(*G[2]));e0s=[i for i,V in enumerate(cols) if V[0]]
    anchor=D['C_anchor_position']
    W=len(D['B_holes']) and len({i%n for i in D['B_holes']})
    Crows={i//x for i in D['C_holes']}
    assert W<anchor+1 and e0s==[x-anchor]
    assert x-anchor not in {i%n for i in D['B_holes']} and x-anchor in Crows
    assert {i%x for i in D['C_holes']}==set(range(d,x))
    assert set(D['C_holes'])=={i*x+j for i in Crows for j in range(d,x)}
    hset={}
    ckill=set()
    a0=[('edge',(0,i),6)for i in range(1,d)]+[('vert',(0,),1),('vert',(0,),5),('boundary',(0,),20)]+[('column',(0,i),2)for i in range(1,d+1)]
    assert len(a0)==2*d+2
    for t in a0:
        u,v=factor(t,2);assert u==e0 and all(i>=d for i,b in v)
        ckill.add(I[t])
    def lh(h):return ((d,F(1)),(d+h,F(-1))) if h<L else ((d,F(1)),)
    C=[lh(h) for h in range(1,d)]
    beta=[factor(('column',(h,0),5),1)[1] for h in range(1,d)]
    assert all(v in R and not dot(v,e0) for v in beta)
    assert [sum(bool(dot(v,c)) for c in C) for v in beta]==[1]*(d-1)
    assert all(dot(v,c)!=0 for v,c in zip(beta,C))
    assert not any(dot(g0,c) for c in C)
    for h,u in enumerate(C,1):
        cand={j for j,V in enumerate(cols) if sum(V[i]*b for i,b in u)}
        assert len(cand)==1
        pos=x-next(iter(cand))
        if pos not in [p for k,p,*w in D['flow_assignments'] if k=='C']:continue
        hset[h]=pos
        bridge=('edge',(h,0),11)
        assert factor(bridge,1)[1]==g0
        V,U=factor(bridge,2)
        assert V==e0+u and all(i>=d for i,b in U)
        cohort=[('edge',(h,i),q)for i in range(d)if i!=h for q in (1,4)]+[('vert',(h,),2),('vert',(h,),4),('boundary',(h,),16)]
        if pos>=W:cohort += [('column',(h,i),5)for i in range(d+1)if i!=h]
        gone=[t for t in cohort if t not in I]
        assert gone==([('edge',(2,3),4)] if h==2 else [])
        assert len(set(cohort+[bridge]))==2*d+2+(d if pos>=W else 0)
        for t in cohort:
            if t not in I:continue
            V,U=factor(t,2)
            assert V==u and all(i>=d for i,b in U)
            assert I[t] not in ckill;ckill.add(I[t])
        assert I[bridge] not in ckill;ckill.add(I[bridge])
    assert (2 in hset)==(len(hset)==d-1)
    assert set(hset.values())=={p for k,p,*w in D['flow_assignments']if k=='C'}
    assert ckill==set(D['C_lower_extra'])
    assert not ckill.intersection(D['B_cohort']+D['additional_weak_cohort']+D['B_boundary19']+D['C_cohort'])
    assert not set(R[g0]).intersection(D['B_cohort'])
    assert D['flow_proven_score']==sum(q[-1]for q in D['flow_assignments'])+2*d+2-int(len(hset)==d-1)

    # Rebuild actual termwise projection from the source with a different
    # row-then-column contraction, preserving exact scalar normalization.
    H=[set(D[k]) for k in ('A_holes','B_holes','C_holes')]
    Ls=[ [tuple((i,v) for i,v in enumerate(row) if v) for row in V] for V in G]
    Rs=[ [tuple((i,v) for i,v in enumerate(row) if v) for row in zip(*V)]for V in J]
    def proj(leg,V):
        m=S[(leg+1)%3];P=defaultdict(F)
        for k,z in V.items():
            a,b=divmod(k,m)
            for i,w in Ls[leg][a]:
                P[i*m+b]+=w*z
        Q=defaultdict(F)
        for k,v in P.items():
            if not v:continue
            i,b=divmod(k,m)
            for j,w in Rs[(leg+1)%3][b]:
                if i*m+j not in H[leg]:Q[i*m+j]+=v*w
        return {k:v for k,v in Q.items() if v}
    def canonical(w,V):
        v=[]
        for Q in V:
            a,r=norm(Q);w*=a;v.append(r)
        return w,tuple(v)
    recovered=[];drop=[]
    for i,(w,V)in enumerate(T):
        Q=[proj(j,A) for j,A in enumerate(V)]
        if any(not q for q in Q):drop.append(i)
        else:recovered.append(canonical(w,Q))
    u,observed,digest=tape(B/D['archive'])
    assert S==u and digest==D['sha256_uncompressed'] and drop==D['dropped']
    assert recovered==[canonical(w,V) for w,V in observed]
    return {'d':d,'source':src.name,'source_sha':sha,'candidate':D['archive'],'candidate_sha':digest,'shape':S,'source_rank':len(T),'target_rank':len(recovered),'dropped':len(drop),'mask_sizes':list(map(len,H)),'all_coefficient_factors_by_independent_exact_projection':True,'B_strong_independent':len(R),'g0_forbidden_cohort_size':len(R[g0]),'C_anchor_terms':len(a0),'C_roles':hset,'per_role_bridge':len(hset),'C_structural_terms':len(ckill),'h2_penalty':int(2 in hset)}
if __name__=='__main__':
    A=[]
    for d,r in [(8,2319),(12,6634)]:
        Q=check(d,r);A.append(Q);print(Q,flush=True)
    Path('audit_B_E35_full_lower_anchor_independent.json').write_text(json.dumps(A,indent=2)+'\n')
