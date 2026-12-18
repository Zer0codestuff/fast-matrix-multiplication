"""Linear circuit for the exact 39x43x53 E20 split/Kronecker witness."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import gzip,hashlib,json,random,sys
from e12_circuit import circuit,Tape,N
from rectangular_cse import optimize
from e20_lane_adjoint import synth

E=Path('../astra-E')

def read(path):
 with gzip.open(path,'rt') as f:
    h=next(f).split();assert h[0]=='FMMQ1';shape=list(map(int,h[1:4]));r=int(h[4])
    W=[];A=[[],[],[]]
    for l in f:
       q=list(map(int,l.split()));W.append(F(*q[:2]));k=2
       for p in range(3):
          n=q[k];u=k+1+2*n;A[p].append(tuple(zip(q[k+1:u:2],q[k+2:u:2],strict=True)));k=u
       assert k==len(q)
    assert len(W)==r
 return shape,A,W

def perm(old,Q):
 s,T,out,W=old;z=[s[i] for i in Q];F=[];O=[]
 for p,(i,j) in enumerate(zip(Q,Q[1:]+Q[:1],strict=True)):
    if (i+1)%3==j:F.append(T[i]);O.append(out[i]);continue
    assert (j+1)%3==i;k=j
    t=T[k];A=Tape(s[i]*s[j]);leaf=[A.atom((u%s[i])*s[j]+u//s[i]) for u in range(s[j]*s[i])]
    F.append(A);O.append([x.x for x in install(t,out[k],leaf)])
 return z,F,O,W

def install(T,out,leaf):
 assert len(leaf)==T.n
 C=leaf[0].C;V=[C.zero,*leaf]
 def val(j):return V[j] if j>=0 else -V[-j]
 for k,a,b in T.code[T.n+1:]:V.append(val(a)+val(b) if k=='A' else val(a)*b)
 return [val(i) for i in out]

def from_cse(forms,n,mode):
 t=Tape(n);P=optimize(forms,n,mode,2);A=[t.atom(i) for i in range(n)]
 def lin(q):return sum(c*A[j] for j,c in q)
 for i,j,c,d in P['helpers']:A.append(lin(((i,c),(j,d))))
 Y=[lin(q) for q in P['final_rows']]
 return t,[(s*Y[j]).x for j,s in P['aliases']],P

def from_forest(forms,n,tree_weight=1,cse_weight=2):
 from rectangular_forest import forest
 P=forest(forms,n,2,cse_weight,tree_weight);C=P['residual_circuit'];t=Tape(n);A=[t.atom(i) for i in range(n)]
 def lin(q):return sum(c*A[j] for j,c in q)
 for i,j,c,d in C['helpers']:A.append(lin(((i,c),(j,d))))
 Y=[lin(q) for q in C['final_rows']];V={}
 for v,(j,p,s,score) in enumerate(P['forest_tree']):
    h,sign=C['aliases'][v];q=sign*Y[h]
    if p>=0:q+=s*V[p]
    V[j]=q
 return t,[(s*V[j]).x for j,s in P['forest_aliases']],P


def leaf(path):
 s,W,weights=read(path);L=[];P=[]
 for p,F0 in enumerate(W):
    n=s[p]*s[(p+1)%3]
    R=[from_cse(F0,n,mode) for mode in (1,2)]
    if '--leaf-forest' in sys.argv:R.extend(from_forest(F0,n,tw,cw) for tw,cw in ((1,1),(1,2),(2,2),(2,3),(4,2)))
    t,o,doc=min(R,key=lambda q:q[2]['ops'])
    L.append(t);P.append(o)
 return s,L,P,weights

def naive_leaf(*shape):
    A=[Tape(shape[i]*shape[(i+1)%3]) for i in range(3)];Y=[[],[],[]]
    for i,j,k in product(*map(range,shape)):
        qs=(i*shape[1]+j,j*shape[2]+k,k*shape[0]+i)
        for t,ix in enumerate(qs):Y[t].append(A[t].atom(ix).x)
    return list(shape),A,Y,[F(1)]*len(Y[0])


def build(outer_mode="fast",inner_mode="fast"):
 a,X,x,w0=leaf(E/'composition-leaf-3x3x6-m40-Q.txt.gz') if outer_mode=='fast' else naive_leaf(3,3,6)
 b,Y,y,w1=perm(leaf(E/'composition-leaf-3x7x13-m203-Q.txt.gz'),(0,2,1)) if inner_mode=='fast' else naive_leaf(3,13,7)
 d,T,out,W,*_=circuit(22,variant='e20')
 s,J,o,W=perm((d,T,out,W),(0,2,1));assert s==[39,43,44]
 q=[a[i]*b[i] for i in range(3)];assert q==[9,39,42]
 shape=[39,43,53];F=[];R=[];plan=[]
 for p in range(3):
    nn=shape[p]*shape[(p+1)%3];C=Tape(nn);F.append(C)
    def slot(i,j):return C.atom(i*shape[(p+1)%3]+j)
    if p==0:prev=[slot(i,j) for i,j in product(range(39),range(43))]
    elif p==1:prev=[slot(i,j) for i,j in product(range(43),range(44))]
    else:prev=[slot(i,j) for i,j in product(range(44),range(39))]
    middle=[f.x for f in install(J[p],o[p],prev)]
    kp=(p+1)%3
    def V(i,j):
        if p==0:return slot(i,j)
        if p==1:return slot(i,j+44)
        return slot(i+44,j)
    kq=(kp+1)%3;an=a[kp]*a[kq];bn=b[kp]*b[kq]
    cx=sum(X[kp].live(x[kp])[1].values());cy=sum(Y[kp].live(y[kp])[1].values())
    W0=[]
    def K(i,j):
        ur,uc=divmod(i,a[kq]);vr,vc=divmod(j,b[kq])
        return V(ur*b[kp]+vr,uc*b[kq]+vc)
    g0=len(C.code)
    if an*cy+len(w1)*cx<=bn*cx+len(w0)*cy:
        G=[install(Y[kp],y[kp],[K(i,j) for j in range(bn)]) for i in range(an)]
        M=[install(X[kp],x[kp],[G[i][j] for i in range(an)]) for j in range(len(w1))]
        W0=[M[j][i].x for i,j in product(range(len(w0)),range(len(w1)))];ordered='D then S'
    else:
        G=[install(X[kp],x[kp],[K(i,j) for i in range(an)]) for j in range(bn)]
        M=[install(Y[kp],y[kp],[G[j][i] for j in range(bn)]) for i in range(len(w0))]
        W0=[u.x for line in M for u in line];ordered='S then D'
    g1=len(C.code)
    for i,j in product(range(9),range(39)):
        W0.append((V(j,42) if p==0 else V(42,i) if p==1 else V(i,j)).x)
    R.append(middle+W0)
    plan.append(dict(phase=p,outer_direct=cx,inner_direct=cy,ordered=ordered,kronecker_program_nodes=g1-g0,original_phase=(2,1,0)[p]))
 allW=W+[x*y for x,y in product(w0,w1)]+[1]*(9*39)
 assert all(len(q)==len(allW)==33396+len(w0)*len(w1)+9*39 for q in R)
 return shape,F,R,allW,plan,(s,J,o,W,a,X,x,w0,b,Y,y,w1)

def composed_adjoint(shape,metadata):
 s,J,o,W,a,X,x,w0,b,Y,y,w1=metadata
 Q=Tape(len(W)+len(w0)*len(w1)+9*39)
 head,ho=synth(J[2],o[2],W,'one')
 H=install(head,ho,[Q.atom(i) for i in range(len(W))])
 U,uu=synth(X[0],x[0],w0,'one');V,vv=synth(Y[0],y[0],w1,'one')
 C0=sum(U.live(uu)[1].values());C1=sum(V.live(vv)[1].values())
 r0,r1=len(w0),len(w1);n0,n1=a[0]*a[1],b[0]*b[1]
 def source(i,j):return Q.atom(len(W)+i*r1+j)
 if r1*C0+n0*C1<=r0*C1+n1*C0:
    G=[install(U,uu,[source(i,j) for i in range(r0)]) for j in range(r1)]
    Z=[install(V,vv,[G[j][i] for j in range(r1)]) for i in range(n0)];route='adjoint S then D'
 else:
    G=[install(V,vv,[source(i,j) for j in range(r1)]) for i in range(r0)]
    R=[install(U,uu,[G[i][j] for i in range(r0)]) for j in range(n1)]
    Z=list(zip(*R));route='adjoint D then S'
 tail=[None]*(9*39)
 for i,j in product(range(n0),range(n1)):
    ur,uc=divmod(i,a[1]);vr,vc=divmod(j,b[1])
    ix=(ur*b[0]+vr)*39+uc*b[1]+vc
    tail[ix]=Z[i][j]+Q.atom(len(W)+r0*r1+ix)
 return Q,[x.x for x in H+tail],dict(route=route,outer_weighted_adjoint=C0,inner_weighted_adjoint=C1)


def audit_archive(T,out,W,seed=18220):
    file=E/'39x43x53_m41867_Q_E20_composed.txt.gz';sha=E/'E20-composed-39x43x53.sha256'
    with gzip.open(file,'rb') as f:actual=hashlib.file_digest(f,'sha256').hexdigest()
    assert actual==sha.read_text().split()[0]
    p=1000000007;B=random.Random(seed)
    def f(q):
        q=F(q);return q.numerator*pow(q.denominator,-1,p)%p
    def evalmod(t,x,o):
        M=[0,*x]
        def v(i):return M[i] if i>=0 else -M[-i]
        for k,a,b in t.code[t.n+1:]:M.append((v(a)+v(b) if k=='A' else v(a)*f(b))%p)
        return [v(j)%p for j in o]
    V=[[B.randrange(p) for _ in range(t.n)] for t in T];L=[evalmod(t,y,o) for t,y,o in zip(T,V,out,strict=True)]
    with gzip.open(file,'rt') as fp:
        assert fp.readline().split()==['FMMQ1','39','43','53','41867']
        for k,line in enumerate(fp):
            X=list(map(int,line.split()));i=2;z=f(F(*X[:2]))
            for s in range(3):
                n=X[i];v=sum(V[s][u]*c for u,c in zip(X[i+1:i+2*n+1:2],X[i+2:i+2*n+1:2],strict=True))
                z=z*v%p;i+=1+2*n
            a,b,c=(q[k] for q in L);assert z==a*b*c*f(W[k])%p,(k,z,a*b*c*f(W[k])%p)
    assert k+1==len(W)
    return dict(pinned_sha256=actual,modular_paired_weighted_products=k+1,prime=p)

def run():
 shape,T,out,W,plan,metadata=build();A0,b,c=shape;r=len(W)
 E0=0;ph=[]
 for p in range(2):
    Q=T[p].live(out[p])[1];ph.append(dict(A=Q['A'],S=Q['S']));E0+=sum(Q.values())
 P=[]
 for mode in ('one','small'):
    X,oo=synth(T[2],out[2],W,mode);_,Q=X.live(oo);P.append((sum(Q.values()),mode,dict(A=Q['A'],S=Q['S']),X,oo))
 X,oo,adj_plan=composed_adjoint(shape,metadata);_,Q=X.live(oo)
 P.append((sum(Q.values()),'factored-leaf-adjoints',dict(A=Q['A'],S=Q['S']),X,oo))
 e,mode,Q,X,oo=min(P,key=lambda k:k[0]);lin=E0+e;ph.append(Q)
 result=dict(shape=shape,products=r,linear=lin,phase_cost=ph,output_mode=mode,kronecker_plan=plan,adjoint_plan=adj_plan,output_candidates=[(m,e,c) for e,m,c,_,_ in P])
 print(result,flush=True)
 g=random.Random(63126)
 for _ in range(2):
    v=[[F(g.randint(-3,4),g.randint(1,5)) for _ in range(t.n)] for t in T[:2]]
    L,R=[t.evaluate(y,o) for t,y,o in zip(T,v,out)]
    got=X.evaluate([a*b for a,b in zip(L,R,strict=True)],oo)
    ref=[sum(v[0][i*b+j]*v[1][j*c+k] for j in range(b)) for k in range(c) for i in range(A0)]
    assert got==ref
 result.update(exact_dense_checks=2*A0*c)
 result.update(audit_archive(T,out,W))
 result['block_margin']={k:(A0*b*c-r)*(2*k-1)-(lin-A0*c*(b-1)) for k in (2,3,4)}
 Path('E20-COMPOSED-39x43x53-CIRCUIT'+('-FOREST' if '--leaf-forest' in sys.argv else '')+'.json').write_text(json.dumps(result,indent=2)+'\n');print(result,flush=True)
if __name__=='__main__':run()
