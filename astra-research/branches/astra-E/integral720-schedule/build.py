#!/usr/bin/env python3
"""Build exact signed-wire schedules over Z for two fixed rectangular tapes."""
from pathlib import Path
import math, json, hashlib, sys, itertools
import numpy as np
from linear import best_linear,cse,reverse,Tape,transpose_rows,multiply_tapes,validate
HERE=Path(__file__).resolve().parent
D=HERE.parents[1]/'astra-D'
S720=D/'verify-D1071-DPS48-all-ring-8x12x12-rank720.json'
LIVE=D/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
S735=HERE/'perminov-r735.json'
SOURCES={720:S720,735:S735}
SHAPES=((8,12),(12,12),(8,12))
SIZE=(96,144,96)
BLOCKS=((2,3),(3,3),(2,3))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(n):
    x=json.loads(SOURCES[n].read_bytes())
    if n==720:A=x['term_factors']
    else:A=[x['u'],x['v'],np.array(x['w']).reshape(n,12,8).transpose(0,2,1).reshape(n,96).tolist()]
    assert [len(u)for u in A]==[n]*3 and all(len(w)==d for v,d in zip(A,SIZE)for w in v)
    return [np.array(u,dtype=np.int64)for u in A]
def rows(A):return [{i:int(c)for i,c in enumerate(l)if c}for l in A]
def comp(v,r,q):return v.reshape(4,r,4,q).transpose(0,2,1,3).reshape(16,r*q)
def local_source_720():
    J=json.loads(S720.read_bytes()); x=json.loads(LIVE.read_bytes())
    assert J['source_sha']==sha(LIVE)
    T=J['companions'];T=list(map(lambda a:np.array(a,dtype=np.int64),T))
    Ti=[np.rint(np.linalg.inv(m)).astype('int64')for m in T]
    Ui=[np.rint(np.linalg.inv(m-np.eye(len(m),dtype=np.int64))).astype('int64')for m in T]
    assert all((m@n==np.eye(len(m))).all() and ((m-np.eye(len(m),dtype=np.int64))@o==np.eye(len(m))).all() for m,n,o in zip(T,Ti,Ui))
    from functools import lru_cache
    @lru_cache(None)
    def pm(i,k,p,q):
        assert min(k,p,q)>=0
        return np.linalg.matrix_power(T[i],k)@np.linalg.matrix_power(Ti[i],p)@np.linalg.matrix_power(Ui[i],q)
    Z=[[],[],[]]
    for h,slot in enumerate(x['slot_factors']):
        for a,Y in enumerate(slot):
            b=(a+1)%3
            # POS: left matrix uses row mode a, col b; ordinary
            # output is transpose of the trace-leg representation.
            R,c=BLOCKS[a]
            W=np.zeros((R*c,SHAPES[a][0]*SHAPES[a][1]),dtype='int64')
            for v,(e,l) in enumerate(Y):
                i,j=divmod(v,4)
                for k,s in l:
                    L=pm(a,k[a],e[2*a],e[2*a+1]);M=pm(b,k[b],e[2*b],e[2*b+1])
                    if a==2:i0,j0=j,i;L,M=M,L
                    else:i0,j0=i,j
                    for p,q,u,w in itertools.product(range(R),range(c),range(R),range(c)):
                        if a==2:val=L[u,p]*M[q,w]
                        else:val=L[p,u]*M[w,q]
                        W[p*c+q,(R*i0+u)*(4*c)+c*j0+w]+=s*val
            Q=np.array(J['inner_recipe'][a],dtype=np.int64).reshape(15,R*c)
            Z[a].append((W,Q))
    return Z
def integral590(M):
    # Primitive factorization of a nonzero 16 × inner-size integer matrix.
    # This is not a rank assertion unless the outer product is checked.
    j=np.where(np.any(M,axis=1))[0][0];z=M[j]
    g=math.gcd(*map(int,z));b=z//g
    f=next(i for i,v in enumerate(b)if v)
    a=M[:,f]//b[f]
    assert np.array_equal(a[:,None]*b[None,:],M)
    i=np.where(a)[0][0]
    return a,b if a[i]>0 else -b
def partition735(A):
    W=[[],[],[]];p=0
    for a,(r,q) in enumerate(BLOCKS):
        for j in range(0,735,15):
            try:
                F=[integral590(comp(v,r,q))for v in A[a][j:j+15]]
                S=F[0][0]
                if not all((np.abs(k)==np.abs(S)).all()and ((k==S).all()or (k==-S).all()) for k,l in F):return None
            except AssertionError:return None
            M=np.zeros((r*q,4*r*4*q),dtype=np.int64)
            for i,j,u,v in itertools.product(range(4),range(4),range(r),range(q)):
                M[u*q+v,(r*i+u)*4*q+q*j+v]=S[4*i+j]
            H=[]
            for row in A[a][len(W[a])*15:(len(W[a])+1)*15]:
                k=np.where(M.any(axis=1))[0]
                ix=[np.where(M[i])[0][0]for i in k]
                Z=row[ix]//M[k,ix]
                assert np.array_equal(Z@M,row)
                H.append(Z)
            W[a].append((M,np.array(H)))
    return W
def factor_validate(P,A):
    for p,a in zip(P,A):assert np.array_equal(np.concatenate([Q@W for W,Q in p],axis=0),a)

def fweight(x,pen=1.0):
    return np.where(x==0,0.,1+pen*(np.abs(x)>1)+0.25*pen*(np.abs(x)>3)+0.25*pen*(np.abs(x)>7))
def basis(W,Q,pen=1.0,wleaf=1.,jump=1,maxsteps=40,noise=0,seed=12):
    W,Q=W.copy(),Q.copy();k=len(W);C=np.eye(k,dtype=np.int64)
    R=np.random.default_rng(seed)
    prev=set()
    for _ in range(maxsteps):
        if noise and R.random()<noise: weights=R.uniform(0.7,1.3,2)
        else:weights=(1,1)
        h=fweight(W,pen).sum(axis=1);g=fweight(Q,pen).sum(axis=0)
        cand=[]
        for t in (-1,1) if jump==1 else (-1,1,-2,2):
            new=W[:,None,:]+t*W[None,:,:]
            rhs=Q[:,None,:]-t*Q[:,:,None]
            delta=weights[0]*(h[:,None]-np.sum(fweight(new,pen),axis=2))
            delta+=wleaf*weights[1]*(g[None,:]-np.sum(fweight(rhs,pen),axis=0))
            np.fill_diagonal(delta,-1e20)
            delta[np.max(abs(new),axis=2)>24]=-1e20
            delta[np.max(abs(rhs),axis=0)>16]=-1e20
            i,j=np.unravel_index(delta.argmax(),delta.shape)
            cand.append((float(delta[i,j]),int(i),int(j),t))
        v,i,j,t=max(cand)
        if v<=0:break
        W[i]+=t*W[j];Q[:,j]-=t*Q[:,i];C[i]+=t*C[j]
        if W.tobytes()in prev:break
        prev.add(W.tobytes())
    return W,Q,C

def prepare(P):
    K=P[0][0].shape[0]
    A=rows(np.concatenate([W for W,Q in P]))
    B=[{i+K*j:c for i,c in t.items()}for j,(W,Q)in enumerate(P)for t in rows(Q)]
    return A,B
def local_compile(P,n,a,orient='best'):
    A,B=prepare(P)
    search=[(2,2,2),(2,4,1),(3,2,2)]
    if orient=='best': x,info=best_linear(A,n,search)
    elif orient=='trans':x=reverse(cse(transpose_rows(A,n),len(A),2,2,normalize=2))
    else:x=cse(A,n,2,2,normalize=2)
    y=cse(B,len(A),2,2,normalize=2)
    z=multiply_tapes(x,y)
    return reverse(z) if a==2 else z, [len(x['gates']),len(y['gates'])]

def save(t,ng,details):
    x=dict(source_sha=sha(SOURCES[t]),stages=ng,info=details)
    p=HERE/f'{details["name"]}-{t}.json';p.write_text(json.dumps(x,separators=(',',':'))+'\n')
    print(p.name,[len(z['gates'])for z in ng],flush=True)

def main():
    for t in map(int,sys.argv[1:] or [720,735]):
        A=load(t);orig=[rows(a) if i<2 else transpose_rows(rows(a),SIZE[i])for i,a in enumerate(A)]
        ng=[]
        for i in range(3):
            z,info=best_linear(orig[i],SIZE[i]if i<2 else t,search=[(1,2,1),(2,2,2)])
            print('flat',t,i,len(z['gates']),info,flush=True);ng.append(z)
        save(t,ng,dict(name='flat'))
        P=local_source_720() if t==720 else partition735(A)
        if P is None:print('no 49×15 consecutive exact block structure');continue
        factor_validate(P,A)
        ng=[]
        for i,p in enumerate(P):
            score=[]
            for pen,lw,jump in [(0,0,1),(1,0.2,1),(1,1,1),(1,2,1),(1,4,1),(.4,1,1),(2,1,2),(1,2,2)]:
                Q=p if not pen else [basis(W,Q,pen,lw,jump)[:2]for W,Q in p]
                for o in ('fwd','trans'):
                    z,info=local_compile(Q,SIZE[i],i,o)
                    validate(z,orig[i])
                    score.append((len(z['gates']),z,[pen,lw,jump,o,*info]))
                v=min(score,key=lambda w:w[0])
                print('factor',t,i,(pen,lw,jump),v[0],v[2],flush=True)
            L,z,info=min(score,key=lambda w:w[0]);ng.append(z)
            print('best',L,info,flush=True)
        save(t,ng,dict(name='local-bases'))
if __name__=='__main__': main()
