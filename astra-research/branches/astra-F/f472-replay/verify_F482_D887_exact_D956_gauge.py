"""Symbolic two-variable D887-to-D956 conjugacy; independent complete projector replay."""
from itertools import product, combinations, permutations
from pathlib import Path
from hashlib import sha256
from flint import fmpq as Q, fmpq_mpoly_ctx as MPC, fmpq_mat as M
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def read(n,h):
    s=(P/n).read_bytes();assert sha256(s).hexdigest()==h
    return json.loads(s)
D=read('verify-D887-DPS48-five-parameter-splice.json','658de66471f71b6b447a1388f005c9c3d684a8103679e9d7eb2b533843f7a1a3')
T=read('verify-D948-DPS48-explicit-palette-torus.json','63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8')['per_vertex']
E=read('verify-D956-DPS48-exterior-exceptional-divisor.json','8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458')['axes']
C=MPC.get(('u','v'),'lex')
uv=C.gens();u,v=uv;one=C.constant(1);zero=C.constant(0)
class F:
    def __init__(s,a,b=one):
        if not hasattr(a,'to_dict'):a=C.constant(a)
        if not hasattr(b,'to_dict'):b=C.constant(b)
        assert b
        if not a:
            s.a=zero;s.b=one;return
        g=a.gcd(b);a=a//g;b=b//g
        k=b.leading_coefficient()
        s.a=a/k;s.b=b/k
    def __add__(a,b):
        if not isinstance(b,F):b=F(b)
        return F(a.a*b.b+b.a*a.b,a.b*b.b)
    __radd__=__add__
    def __neg__(a):return F(-a.a,a.b)
    def __sub__(a,b):
        if not isinstance(b,F):b=F(b)
        return a+-b
    def __rsub__(a,b):return F(b)+-a
    def __mul__(a,b):
        if not isinstance(b,F):b=F(b)
        return F(a.a*b.a,a.b*b.b)
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,F):b=F(b)
        return F(a.a*b.b,a.b*b.a)
    def __pow__(a,j):return F(a.a**j,a.b**j)
    def __eq__(a,b):
        if not isinstance(b,F):b=F(b)
        return a.a==b.a and a.b==b.b
    def __bool__(a):return bool(a.a)
    def ev(a):return a.a(0,0)/a.b(0,0)
    def str(a):return str(a.a),str(a.b)
I=[int(i%5==0)for i in range(16)]
IJ=list(product(range(4),repeat=2))
def mm(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in IJ]
def mv(A,B):return [sum(A[4*i+j]*B[j]for j in range(4))for i in range(4)]
def tp(A):return [A[4*j+i]for i,j in IJ]
def pt(s,x,y):
    a=F(0)
    for z in s.replace(' ','').replace('-', '+-').split('+'):
        if not z:continue
        w=F(-1 if z.startswith('-')else 1)
        for t in z.lstrip('-').split('*'):
            if t=='x':w*=x
            elif t=='y':w*=y
            elif t.startswith('x^'):w*=x**int(t[2:])
            elif t.startswith('y^'):w*=y**int(t[2:])
            else:w*=Q(t)
        a+=w
    return a
def polys(L):
    Y=[[{}for _ in range(4)]for h in range(64)]
    for k,W in L:
        for i,q in W:Y[i//4][i%4][tuple(k)]=q
    return [[C.from_dict(w)for w in q]for q in Y]
sg=lambda p:(-1)**sum(p[i]>p[j]for i,j in combinations(range(len(p)),2))
def det(A,n):
    return sum(sg(s)*prod(A[i*n+s[i]]for i in range(n))for s in permutations(range(n)))
def prod(it):
    v=F(1)
    for z in it:v*=z
    return v
def adj(A):
    return [(-1)**(i+j)*det([A[4*r+s]for r,s in IJ if r!=j and s!=i],3)for i,j in IJ]
styles=[(F(2*v-u-1,2*v+u+1),F(u+1-2*v,u-1-2*v)),(F(-u-1),F(-one,u+1)),(F(-u-1-2*v,u+1-2*v),F(u+1-2*v,u-1-2*v))]
Z=[];weights=[]
for a,(x,y) in enumerate(styles):
    X=D['local_vertex_tapes'][a];g=X['scale']
    L,R=[polys(X[w])for w in ('L_channels','R_channels')]
    den=g*C.from_dict({tuple(k):c for k,c in D['denominators'][a]})
    W=[[F(aa[i]*bb[j],den**2)for i,j in IJ]for aa,bb in zip(L[:32],R[:32])]
    ww=[sum(s[i]for i in range(0,16,5))for s in W]
    assert all(w and all(k.total_degree()==0 for k in (w.a,w.b))for w in ww)
    weights.append(ww)
    W=[[v/w for v in s]for s,w in zip(W,ww)]
    b=sum(E[a]['gauge_right_idempotent'],[]);t=x-1
    G=[t*i+(1-t)*q for i,q in zip(I,b)]
    H=[i+(t-1)*q for i,q in zip(I,b)]
    S=[]
    for s in T[a]['slot_projectors']:
        A=[pt(z,x,y)for z in s['outer_numerator']]
        d=pt(s['trace_denominator'],x,y)
        if E[a]['transpose_for_sparse']:A=tp(A)
        A=mm(mm(G,A),H)
        if E[a]['transpose_for_sparse']:A=tp(A)
        A=[z/(t*d)for z in A]
        assert sum(A[i]for i in range(0,16,5))==1
        S.append(A)
    def seed(A):
        j=next(j for j in range(4)if any(A[0][4*i+j].ev()for i in range(4)))
        return [A[0][4*i+j]for i in range(4)]
    X=[mv(A,seed(W))for A in W];Y=[mv(A,seed(S))for A in S]
    J=next(j for j in combinations(range(32),4)if M([[X[k][i].ev()for k in j]for i in range(4)]).det())
    XP=[X[k][i]for i in range(4)for k in J];YP=[Y[k][i]for i in range(4)for k in J]
    assert det(XP,4).ev() and det(YP,4).ev()
    G=mm(YP,adj(XP));d=det(XP,4)
    assert all(mm(A,G)==mm(G,B)for A,B in zip(S,W))
    assert det(G,4).ev()
    row=dict(vertex=a,slot_frame=J,local_trace_weights=[w.str()for w in ww],x=x.str(),y=y.str(),
        conjugating_matrix=[(w/d).str()for w in G],projector_identities=512)
    print(a,J,'all',row['projector_identities'],'entries',flush=True)
    Z.append(row)
assert all(prod(w)==1 for w in zip(*weights))
out=p/'verify_F482_D887_exact_D956_gauge.json'
out.write_text(json.dumps(Z,indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest())
