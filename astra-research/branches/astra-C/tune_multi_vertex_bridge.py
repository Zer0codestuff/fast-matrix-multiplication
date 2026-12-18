"""Optimize the two one-dimensional skew-repair gauges JOINTLY for k=2 cut."""
from multi_vertex_bridge import *
from lita_multi_cut import select,lo
from lita_triangle_bridge import tensor
from joint_lita_exchange import inv,bit
from collections import defaultdict
from construct import independent_columns

def plane(S,R,side,rng):
    n=S.shape[0];d=n//2;F0=S.factors[0] if side==0 else S.factors[2].transpose(0,2,1)
    r0=(d if side==0 else 0);free=[r0+r for r in R];leave=[i for i in range(n) if i not in R and i-d not in R]
    M=F0[:,leave,:].reshape(S.rank,-1);K=F0[:,free,:].reshape(S.rank,-1)
    must,opt,off=sid(n,R,side);basis,_,_=select(K%lo,must+opt);assert len(basis)==K.shape[1]-1
    cols=list(map(int,independent_columns(K[basis])));tail=next(i for i in range(K.shape[1]) if i not in cols)
    den,V=scaled_inverse(K[np.ix_(basis,cols)]);D=K[:,cols];
    assert len(V)*magnitude(V)*max(magnitude(M[basis]),magnitude(K[basis,tail]))<=I64_MAX
    A=den*M-D@(V@M[basis]);Z=den*K[:,tail]-D@(V@K[basis,tail]);assert not A[must].any() and not Z[must].any()
    H=A@rng.integers(0,lo,(A.shape[1],5))%lo
    fixed=bit(np.flatnonzero(~H.any(axis=1)&(Z%lo==0)))
    ids=np.flatnonzero(Z%lo!=0);Y=H[ids]*np.array([pow(int(Z[i])%lo,-1,lo) for i in ids])[:,None]%lo
    g=defaultdict(list)
    for i,k in zip(ids,Y):g[tuple(k)].append(int(i))
    candidates=[((fixed|bit(v)),v[0],len(v)) for v in g.values()]
    return A,Z,den,off,candidates,basis

def fill(A,Z,den,q):
    if Z[q]<0:d=-int(Z[q]);sg=-1
    else:d=int(Z[q]);sg=1
    assert d*magnitude(A)+magnitude(Z)*magnitude(A[q])<=I64_MAX
    return d*A-sg*Z[:,None]*A[q],d*den

def exact(S,L,R,xx,yy):
    A,Z,a0,Loff,_,_=L;C,X,b0,Roff,_,_=R;assert Loff==Roff
    A,a=fill(A,Z,a0,xx);C,b=fill(C,X,b0,yy);n=S.shape[0]
    C=C.reshape(S.rank,n-4,n).transpose(0,2,1).reshape(S.rank,-1)
    good=np.flatnonzero(A.any(axis=1)&C.any(axis=1));Q={}
    for i in good:
        w=S.weights[i]/(a*b);G=[]
        for U in (A[i],S.factors[1][i].ravel(),C[i]):
            v,z=normalize({int(k):int(U[k]) for k in np.flatnonzero(U)});G.append(v);w*=z
        Q[int(i)]=(w,*G)
    add=[];dead=set();done=[]
    for r in [2,3]:
        J=[Loff+26*r+i for i in [14,16,15,23,0]]
        if not all(i in Q for i in J):continue
        V=[(Q[j][0],Q[j][3],Q[j][1],Q[j][2]) for j in J]
        Y=try_bridge(V[:2],V[2:4],V[4:],Counter())
        if Y:done.append(r);dead.update(J);add.extend((w,b,c,a) for w,a,b,c in Y)
    out,ds=compress([u for i,u in Q.items() if i not in dead]+add)
    return out,dict(raw=len(Q),bridges=done,coalescence=ds)

def run(n):
    S=square(ref,n);R=[2,3];rng=np.random.default_rng(641803)
    P1=plane(S,R,0,rng);P2=plane(S,R,1,rng)
    A={};best_z=0
    for u,x,a in P1[4]:
        for v,y,b in P2[4]:
            z=(u|v).bit_count();best_z=max(best_z,z)
            if z>=best_z-3:A.setdefault(z,[]).append((x,y))
    stats=[];best=(S.rank+1,None,None);cap=60
    for z in range(best_z,max(best_z-3,0)-1,-1):
        for x,y in A.get(z,[])[:cap]:
            V,E=exact(S,P1,P2,x,y);assert E['raw']==S.rank-z
            if len(V)<best[0]:best=(len(V),V,dict(gauge=[x,y],**E));print(n,'improved',best[0],best[2],flush=True)
            stats.append(len(V));
            if len(stats)>=cap:break
        if len(stats)>=cap:break
    if best[1]:
        name=f'{n-4}x{n}x{n}_m{best[0]}_joint_multi_vertex_Q.txt.gz';write(BASE/name,(n-4,n,n),best[1]);
    return dict(n=n,total=S.rank,best=best[0],description=best[2],counts_by_zero={k:len(v) for k,v in A.items() if k>=best_z-3},candidate_gauges=[len(P1[4]),len(P2[4])],schemes_exact=len(stats),file=name)

if __name__=='__main__':
    out=[run(int(n)) for n in sys.argv[1:]]
    with (BASE/('C-FMM-21-tuned-multivertex-'+'-'.join(sys.argv[1:])+'.json')).open('x') as f:json.dump(out,f,indent=2);f.write('\n')
