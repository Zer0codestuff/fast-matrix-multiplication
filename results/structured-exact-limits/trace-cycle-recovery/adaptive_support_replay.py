#!/usr/bin/env python3
"""Verify adaptive support discovery and a nontrivial pilot-pair rejection over Q."""
from itertools import product
from random import Random
import numpy as np
from sympy import Matrix
from pivot_list_replay import (
    Pivot, basis, chart, common_probes, d, Id, ints, inv, margins,
    n, rr, samples, swap, vecI
)

rng=Random(1708761)
def rnd():
    return np.array([rng.randrange(-3,4)for _ in range(d)],dtype=np.int64)
def span_rows(A):
    if not len(A):return np.zeros((0,d),dtype=object)
    M=Matrix(A.tolist())
    c=M.T.rref()[1]
    return np.array([A[i]for i in c],dtype=object).reshape(-1,d)
def outside(A,y):
    # All entries in this program are exact. These ranks only concern
    # row vectors of length d, not the dense certification tensor.
    return rr(np.vstack((A,np.asarray(y,dtype=object))))>len(A)

def paired_negative():
    F=basis.reshape(d,n,n)
    T=np.einsum('aij,bjk,ckl,dli->abcd',F,F,F,F,optimize=True)
    U=T.copy();U[0]+=U[1]
    S=T.copy();S[0,4,3,0]+=1
    assert margins(S-T,(0,2))==[1,1]
    assert margins(S-U,(0,2))==[1,d-1]
    obs=[samples(S,(1,0,2),{3:vecI}),samples(S,(3,0,2),{1:vecI})]
    for k,W in enumerate([T,U]):
        A=samples(W,(1,0,2),{3:vecI})
        B=samples(W,(3,0,2),{1:vecI})
        mu=[margins(V-w,(1,2))for V,w in zip(obs,(A,B))]
        assert mu==([[1,1],[1,1]] if k==0 else [[1,2],[1,2]])
        L,R=Pivot(A,vecI,swap),Pivot(B,vecI,Id)
        assert np.array_equal(L.b,R.b)
        for e,f in product(basis,repeat=2):
            assert np.array_equal(L.op(e)@R.op(f),R.op(f)@L.op(e))
    probe_counts=[]
    for a in (0,2):
        data=[[],[]]
        for j in range(6):
            w={i:rnd()for i in range(4)if i!=a}
            Y=samples(S,(a,),w)
            for k,F in enumerate((T,U)):data[k].append(Y-samples(F,(a,),w))
        probe_counts.append([rr(np.stack(A))for A in data])
    assert probe_counts[0]==[1,1]
    assert probe_counts[1][0]==1 and probe_counts[1][1]>2
    print('pilot negative: both pairs pass local ranks, pairing and commutants; shared four-mode probes',probe_counts,'reject wrong pair',flush=True)

class Oracle:
    def __init__(self,T,refs):
        self.T=T;self.refs=refs;self.q={'column':0,'row':0,'full':0}
    def call(self,p,i,x,h,b=None,c=None):
        fixed={j:self.refs[j]for j in (1,2,4,5)if j not in (p,i)}
        fixed.update({p:x,i:h})
        if b is not None:fixed[0]=b
        if c is not None:fixed[3]=c
        kind,free=('column',(0,)) if c is not None else (('row',(3,)) if b is not None else ('full',(0,3)))
        self.q[kind]+=d**len(free)
        return samples(self.T,free,fixed)

def choose_pivot_probe(C,P):
    M=Matrix(C.tolist())if len(C) else Matrix.zeros(0,d)
    Q=np.array([list(x)for x in M.nullspace()],dtype=object)
    for _ in range(100):
        z=ints(np.array([rng.randrange(-3,4)for _ in Q],dtype=object)@Q)
        if Matrix((P.G@z).reshape(n,n).tolist()).det()!=0:return z
    raise AssertionError('no invertible C probe found')

def adaptive(oracle,sites):
    U=np.zeros((0,d),dtype=object);V=U.copy()
    Hs=[];updates=0
    for p,i,J,xs,order in sites:
        Ps=[J.op(x)for x in xs]
        assert np.array_equal(Ps[0],Id)
        def pred(q,H):
            P=Ps[q]
            return J.b@(P@H if order=='PH' else H@P)
        while True:
            c=choose_pivot_probe(V,J)
            K=inv((J.G@c).reshape(n,n))
            W=[]
            for e in basis:
                a=oracle.call(p,i,xs[0],e,c=c)
                R=(J.G@J.bi@a).reshape(n,n)
                W.append(J.J@np.kron(np.eye(n,dtype=object),(K@R).T)@J.G)
            fail=None
            for _ in range(5):
                h,b,y=rnd(),rnd(),rnd()
                P=sum((k*A for k,A in zip(h,W)),start=np.zeros((d,d),dtype=object))
                for q,x in enumerate(xs):
                    F=pred(q,P)
                    er=oracle.call(p,i,x,h,c=y)-F@y
                    ec=oracle.call(p,i,x,h,b=b)-b@F
                    if outside(U,er) or outside(V,ec):
                        fail=h;break
                if fail is not None:break
            if fail is None:
                Hs.append(W);break
            Obs=[oracle.call(p,i,x,fail)for x in xs]
            Wtrue=J.recover(Obs,xs,order)
            assert Wtrue is not None
            E=[S-pred(q,Wtrue)for q,S in enumerate(Obs)]
            before=(len(U),len(V))
            U=span_rows(np.vstack([U]+[a.T for a in E]))
            V=span_rows(np.vstack([V]+E))
            assert (len(U),len(V))!=before and max(len(U),len(V))<=2
            updates+=1
            print('actual support discovery at raw site',i,'dimensions',len(U),len(V),flush=True)
    return Hs,updates

def fixture():
    G=[];refs=[]
    for s in (6113,6155,6127,6147,6120,6199):
        A,b=chart(s);G.append(A);refs.append(b)
    F=[A.T.reshape(d,n,n)for A in G]
    T=np.einsum('aij,bjk,ckl,dlm,emn,fni->abcdef',*F,optimize=True)
    def mul(fs):
        out=np.array(fs[0],dtype=np.int64)
        for a in fs[1:]:out=np.multiply.outer(out,a)
        return out
    E=mul([G[0][0],G[1][0],G[2][1],G[3][0],G[4][0],G[5][0]])
    E-=mul([G[0][2],G[1][0],G[2][0],G[3][4],G[4][0],G[5][1]])
    assert margins(E,(0,3))==[2,2]
    S=T+E
    left=samples(S,(1,0,3),{i:refs[i]for i in (2,4,5)})
    right=samples(S,(4,0,3),{i:refs[i]for i in (1,2,5)})
    assert np.array_equal(left,samples(T,(1,0,3),{i:refs[i]for i in (2,4,5)}))
    assert np.array_equal(right,samples(T,(4,0,3),{i:refs[i]for i in (1,2,5)}))
    L=Pivot(left,refs[1],swap@G[3]);R=Pivot(right,refs[4],G[3].astype(object))
    assert np.array_equal(L.b,R.b)
    O=Oracle(S,refs)
    H,k=adaptive(O,[(1,2,L,common_probes(refs[1],[L]),'PH'),(4,5,R,common_probes(refs[4],[R]),'HP')])
    LM=np.array([[ints(L.op(e)@h)for h in H[0]]for e in basis])
    RM=np.array([[ints(h@R.op(e))for h in H[1]]for e in basis])
    beta=ints(L.b)
    fbound=n**6*max(int(np.max(np.abs(x)))for x in F)**6
    rbound=d*d
    for A in (beta,LM,RM):rbound*=max(1,int(np.max(np.abs(A))))
    assert max(fbound,rbound)<2**31
    Pred=np.einsum('bu,pruv,qsvc->bprcqs',beta,LM,RM,optimize=True)
    assert np.array_equal(T,Pred)
    assert margins(S-Pred,(0,3))==[2,2]
    assert k==2 and O.q['full']==2*3*d*d
    print('adaptive native recovery exact',Pred.size,'coefficients, updates',k,'scalar calls after pilot calibration',O.q,flush=True)

if __name__=='__main__':
    paired_negative()
    fixture()

