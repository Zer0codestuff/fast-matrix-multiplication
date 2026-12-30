#!/usr/bin/env python3
# Independent small finite-field verification of exact-cycle filtration
# identities. Not a finite extrapolation to the onset theorem.
from itertools import combinations, product
import random, json


def basis(rows,n,p):
    a=[[x%p for x in row] for row in rows]; k=0
    for j in range(n):
        pivot=next((i for i in range(k,len(a)) if a[i][j]),None)
        if pivot is None: continue
        a[k],a[pivot]=a[pivot],a[k]; z=pow(a[k][j],-1,p)
        a[k]=[x*z%p for x in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:
                c=a[i][j];a[i]=[(x-c*y)%p for x,y in zip(a[i],a[k])]
        k+=1
    return a[:k]


def ann(rows,n,p):
    a=basis(rows,n,p); piv=[next(i for i,x in enumerate(v) if x) for v in a]; out=[]
    for j in range(n):
        if j in piv: continue
        x=[0]*n;x[j]=1
        for i,k in enumerate(piv): x[k]=-a[i][j]%p
        out.append(x)
    return out


def meet(a,b,n,p):return ann(ann(a,n,p)+ann(b,n,p),n,p)

def matvec(M,x,p):return [sum(a*b for a,b in zip(row,x))%p for row in M]
def dot(x,y,p):return sum(a*b for a,b in zip(x,y))%p

def check_sub(F,edges,q,p):
    checks=0
    for j,A in enumerate(edges):
        rr=len(F[j+1])
        for M in A:
            for x in F[j]:
                assert len(basis(F[j+1]+[matvec(M,x,p)],q,p))==rr; checks+=1
    return checks


def filtration(q,r,t,p,edges,UK):
    F=[([[] for _ in range(t)],None),([[ [int(i==j) for i in range(q)] for j in range(q)] for _ in range(t)],None)]
    # type marks the grade ending at this upper submodule
    stats={'modular':0,'subrep':0,'exception_vertices':0,'typed':0}
    exceptional=set()
    for a,(U,K) in enumerate(UK):
        stat=[0]*t; G=[F[0]]
        for i in range(1,len(F)):
            lo=F[i-1][0];hi,typ=F[i]
            L=[];J=[];ints=[];midd=[]
            for v in range(t):
                u=meet(U[v],hi[v],q,p); k=meet(K[v],hi[v],q,p)
                ul=meet(U[v],lo[v],q,p);kl=meet(K[v],lo[v],q,p)
                L.append(basis(k+lo[v],q,p));J.append(basis(u+lo[v],q,p))
                midd.append(len(J[-1])-len(L[-1]));stat[v]+=midd[-1]
                assert midd[-1]==(len(u)-len(k))-(len(ul)-len(kl));stats['modular']+=1
            supp=[v for v,x in enumerate(midd) if x]
            assert all(x in [0,1] for x in midd)
            if supp:assert supp==list(range(supp[0],supp[-1]+1))
            if typ is None:
                G += [(L,None),(J,a if supp else None),(hi,None)]
            else:
                assert len(supp)<=1
                exceptional.update(supp); G.append((hi,typ))
        assert stat==[1]*t
        # drop zero grades; check nesting and all flags stable
        F=[G[0]]
        for hi,typ in G[1:]:
            if all(len(a)==len(b) and basis(a,q,p)==basis(b,q,p) for a,b in zip(hi,F[-1][0])):continue
            for a_,b_ in zip(hi,F[-1][0]):assert len(basis(a_+b_,q,p))==len(a_)
            stats['subrep']+=check_sub(hi,edges,q,p);F.append((hi,typ))
        assert len(F)-1<=3**(a+1)
    stats['exception_vertices']=len(exceptional);stats['typed']=sum(typ is not None for _,typ in F)
    for v in range(t):
        if v not in exceptional:
            types={typ for i,(hi,typ) in enumerate(F[1:],1) if typ is not None and len(hi[v])>len(F[i-1][0][v])}
            assert types==set(range(r));assert r<=q
    return stats


def two_vertex_fixture(q,r,p):
    # all q² matrix-unit label tests of a single map; source U=line,K=0;
    # target U=full,K=kernel of row. Valid width q, r>q for q>=2.
    I=[[int(i==j) for i in range(q)] for j in range(q)]
    ids=list(product(range(q),repeat=2))[:r]
    E=[];UK=[]
    for i,j in ids:
        M=[[0]*q for _ in range(q)];M[i][j]=1;E.append(M)
        UK.append(([[I[j]],I],[[],[x for h,x in enumerate(I) if h!=i]]))
    out=filtration(q,r,2,p,[E],UK);out.update(balanced_pack(q,r,2,p,[E],UK));return out


def gauge_fixture(q,r,t,p,seed):
    # disjoint exact label channels under arbitrary independent GL_q gauges;
    # attach arbitrary hidden dimensions to witness subobjects where possible.
    rng=random.Random(seed)
    GL=[];Gi=[]
    for _ in range(t):
        while True:
            M=[[rng.randrange(p) for _ in range(q)] for _ in range(q)]
            if len(basis(M,q,p))==q:break
        a=[row+[int(i==j) for j in range(q)] for i,row in enumerate(M)];N=basis(a,2*q,p)
        assert [x[:q] for x in N]==[[int(i==j) for j in range(q)] for i in range(q)]
        GL.append(M);Gi.append([x[q:] for x in N])
    def col(M,k):return [row[k] for row in M]
    edges=[]
    for v in range(t-1):
        A=[]
        for a in range(r):
            B=[[GL[v+1][i][a]*Gi[v][a][j]%p for j in range(q)] for i in range(q)];A.append(B)
        edges.append(A)
    UK=[]
    for a in range(r):
        K=[];U=[]
        for v in range(t):
            if v==0: starts={i:rng.randrange(t+1) for i in range(r) if i!=a}
            chosen=[i for i,start in starts.items() if v>=start]+[i for i in range(r,q) if rng.randrange(2)]
            K.append([col(GL[v],i) for i in chosen]);U.append(K[-1]+[col(GL[v],a)])
        UK.append((U,K))
    out=filtration(q,r,t,p,edges,UK);out.update(balanced_pack(q,r,t,p,edges,UK));return out


def balanced_pack(q,r,t,p,edges,UK):
    stats={'double_bigrades':0,'flag_cuts':0,'flag_subrep':0,'flag_segments':0,'flag_threshold_moves':0}
    whole=[[int(i==j) for i in range(q)] for j in range(q)]
    def pack(labels,lo,hi):
        if hi-lo==1:return [(lo,hi,None,None)]
        if len(labels)==1:
            a=labels[0];U,K=UK[a]
            return [(lo,hi,[[[] for _ in range(lo,hi)],K[lo:hi],U[lo:hi],[whole for _ in range(lo,hi)]],{a:2})]
        mid=len(labels)//2;A=labels[:mid];B=labels[mid:]
        P=pack(A,lo,hi);Q=pack(B,lo,hi)
        cuts=sorted(set([lo,hi]+[v[0] for v in P+Q]));assert len(cuts)-1<=len(P)+len(Q)-1
        out=[]
        for start,end in zip(cuts,cuts[1:]):
            if end-start==1:out.append((start,end,None,None));continue
            p0,p1,F,fa=next(x for x in P if x[0]<=start<x[1]);q0,q1,J,jb=next(x for x in Q if x[0]<=start<x[1])
            assert F is not None and J is not None
            F=[x[start-p0:end-p0] for x in F];J=[x[start-q0:end-q0] for x in J]
            assert len(F)-1<=2*len(A)+1 and len(J)-1<=2*len(B)+1
            # actual bigrade dimensions, using both lex refinement orders
            Z={};chain=[F[0]]
            for i in range(1,len(F)):
                for j in range(1,len(J)):
                    hi_=[];Z[i,j]=[]
                    for v in range(end-start):
                        x=meet(F[i][v],J[j][v],q,p);y=meet(F[i-1][v],J[j][v],q,p);z=meet(F[i][v],J[j-1][v],q,p)
                        d=len(x)-len(basis(y+z,q,p));Z[i,j].append(d)
                        h=basis(F[i-1][v]+x,q,p);g=basis(J[j-1][v]+x,q,p)
                        assert len(h)-len(basis(F[i-1][v]+z,q,p))==d
                        assert len(g)-len(basis(J[j-1][v]+y,q,p))==d
                        hi_.append(h);stats['double_bigrades']+=1
                    chain.append(hi_)
            sel={}
            for a in A:
                i=fa[a];Js=[]
                for v in range(end-start):
                    zz=[j for j in range(1,len(J)) if Z[i,j][v]];assert len(zz)==1 and Z[i,zz[0]][v]==1;Js.append(zz[0])
                assert Js==sorted(Js,reverse=True);sel[a]=[(i,j) for j in Js]
            for b in B:
                j=jb[b];Is=[]
                for v in range(end-start):
                    zz=[i for i in range(1,len(F)) if Z[i,j][v]];assert len(zz)==1 and Z[zz[0],j][v]==1;Is.append(zz[0])
                assert Is==sorted(Is,reverse=True);sel[b]=[(i,j) for i in Is]
            cut=[0];moves=0
            for v in range(1,end-start):
                c=sum(sel[a][v]!=sel[a][v-1] for a in labels);moves+=c
                if c:cut.append(v)
            stats['flag_threshold_moves']+=moves;stats['flag_cuts']+=len(cut)-1
            assert moves<=4*len(A)*len(B)
            cut.append(end-start)
            for u,v in zip(cut,cut[1:]):
                if v-u==1:out.append((start+u,start+v,None,None));continue
                ids={a:(sel[a][u][0]-1)*(len(J)-1)+sel[a][u][1] for a in labels}
                assert len(set(ids.values()))==len(labels)
                keep=sorted(set([0,len(chain)-1]+[x for i in ids.values() for x in [i-1,i]]))
                C=[chain[i][u:v] for i in keep];ind={a:keep.index(i) for a,i in ids.items()}
                assert len(C)-1<=2*len(labels)+1
                for sub in C:stats['flag_subrep']+=check_sub(sub,edges[start+u:start+v-1],q,p)
                # selected literal grade module: each desired arrow has rank1, others zero
                for a,i in ind.items():
                    for w in range(v-u):assert len(C[i][w])-len(C[i-1][w])==1
                    for w in range(v-u-1):
                        for b,M in enumerate(edges[start+u+w]):
                            dst=C[i-1][w+1]
                            rr=len(basis(dst+[matvec(M,x,p) for x in C[i][w]],q,p))-len(dst)
                            assert rr==int(a==b)
                out.append((start+u,start+v,C,ind))
        return out
    segs=pack(list(range(r)),0,t);stats['flag_segments']=len(segs)
    G=[0,1]
    for i in range(2,r+1):
        a=i//2;b=i-a;G.append((4*a*b+1)*(G[a]+G[b]-1))
    assert len(segs)<=G[r]
    if q<r:assert all(y-x==1 for x,y,*_ in segs)
    return stats

def triangle_witness():
    # independent find of size-6 induced coordinate triangle packing in 3³.
    all_=list(product(range(3),repeat=3))
    for s in combinations(all_,6):
        pairs=[{(x[i],x[j]) for x in s} for i,j in [(0,1),(1,2),(2,0)]]
        if min(map(len,pairs))<6:continue
        if sum((x,y) in pairs[0] and (y,z) in pairs[1] and (z,x) in pairs[2] for x,y,z in all_)==6:return s
    raise AssertionError('no coordinate witness')


def mm(A,B,p):return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]
def trace(A,p):return sum(A[i][i] for i in range(len(A)))%p

def copy_quotient_check(p):
    q=3;r=6;s=triangle_witness();A=[[] for _ in range(3)]
    for x in s:
        for v,(i,j) in enumerate([(0,1),(1,2),(2,0)]):
            m=[[0]*q for _ in range(q)];m[x[i]][x[j]]=1;A[v].append(m)
    for i,j,k in product(range(r),repeat=3):assert trace(mm(mm(A[0][i],A[1][j],p),A[2][k],p),p)==int(i==j==k)
    flat=lambda A:[a for row in A for a in row]
    P=[[flat(M) for M in A[0]], [flat(mm(M,N,p)) for M in A[0] for N in A[1]]]
    tests=[ [mm(M,N,p) for M,N in zip(A[1],A[2])], A[2] ]
    ranks=[];coords=[]
    for j in range(2):
        U=basis(P[j],q*q,p); Q=[[trace(mm([u[k*q:(k+1)*q] for k in range(q)],N,p),p) for N in tests[j]] for u in U]
        assert len(basis(Q,r,p))==r
        H=[]
        for h in range(q+1):
            G=[[int(i==k) for i in range(q*q)] for k in range(h*q)]
            W=meet(U,G,q*q,p)
            H.append(basis([[trace(mm([u[k*q:(k+1)*q] for k in range(q)],N,p),p) for N in tests[j]] for u in W],r,p))
        ranks.append([len(x) for x in H]);coords.append(H)
    for a,b in zip(coords[0],coords[1]):assert len(basis(a+b,r,p))==len(b)
    return {'witness':s,'brent':r**3,'copy_ranks':ranks}


def main():
    ans={}; stat={'modular':0,'subrep':0,'fixtures':0,'double_bigrades':0,'flag_cuts':0,'flag_subrep':0,'flag_segments':0,'flag_threshold_moves':0}
    for p in (2,3,5,7):
        two=[]
        for q in (2,3,4):
            z=two_vertex_fixture(q,q+1,p);two.append(z)
            for k in stat:
                if k in z:stat[k]+=z[k]
            stat['fixtures']+=1
        for seed in range(15):
            z=gauge_fixture(4,3,10,p,seed)
            for k in stat:
                if k in z:stat[k]+=z[k]
            stat['fixtures']+=1
        ans[str(p)]={'two':two,'cycle':copy_quotient_check(p)}
    print(json.dumps({'census':stat,'fields':ans},sort_keys=True,indent=2))
if __name__=='__main__':main()
