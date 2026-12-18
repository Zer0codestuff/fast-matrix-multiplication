#!/usr/bin/env python3
"""Fast finite-field probe for a rational four-variable chart, no finite-test conclusions."""
from residual_formal_chart import *
import numpy as np
from collections import Counter
import os
P0=int(os.environ.get('FMM_PRIME',1009))
def Kp(a):return (a.numerator*pow(a.denominator,-1,P0))%P0
def arr(v,n):
    r=np.zeros(n,dtype=np.int64)
    for i,x in v.items():r[i]=Kp(F(x))
    return r
def inv_mat(M):
    n=len(M)
    M=np.concatenate([M,np.eye(n,dtype=np.int64)],axis=1)
    for i in range(n):
        k=next(k for k in range(i,n) if M[k,i])
        M[[i,k]]=M[[k,i]];M[i]=(M[i]*pow(int(M[i,i]),-1,P0))%P0
        for j in range(n):
            if j!=i:M[j]=(M[j]-M[j,i]*M[i])%P0
    return M[:,n:]
def chart(name,ix,K):
    D0,T,V=load(name);J=J_of(T)
    if os.environ.get('FMM_TERM_GAUGE'):
        anchors=dict([(2,0),(4,4),(7,5),(12,2)])
        M0=set()
        for i,row in enumerate(T):
            for m in (0,2):
                k=anchors[i] if m==2 and i in anchors else next(k for k in sorted(range(8),key=lambda j:(abs(row[m][j]),j)) if row[m][k])
                M0.add(24*i+8*m+k)
                for v in V:
                    a=v.get(24*i+8*m+k,0)/F(row[m][k])
                    if not a:continue
                    zz={24*i+8*m+j:-a*x for j,x in enumerate(row[m]) if x}
                    zz.update({24*i+8+j:a*x for j,x in enumerate(row[1]) if x})
                    add(v,zz,F(1))
        assert not M0.intersection(ix) and all(all(v.get(i,0)==0 for i in M0) for v in V)
        assert all(not lin_apply(J,v) for v in V)
        J=[{} if i in M0 else u for i,u in enumerate(J)]
    P,_=elim(J,keep=True)
    assert len(P)==348
    pl=[(k,arr(r,512),arr(h,384)) for k,(r,h) in sorted(P.items(),reverse=True)]
    V=np.stack([arr(u,384) for u in V])
    Vi=(inv_mat(V[:,ix].T).T@V)%P0
    assert np.array_equal(Vi[:,ix],np.eye(4,dtype=np.int64))
    B={Z:arr(initialflat(T),384)}
    B.update({e:v for e,v in zip(E,Vi)})
    C={}
    def pack(v):return v.reshape(16,3,8)
    for u,v in B.items():C[u]=pack(v)
    for d in range(2,K+1):
        t=time.monotonic();W={u:np.zeros((8,8,8),dtype=np.int64) for u in powers(d)}
        I={j:[(u,C[u]) for u in C if sum(u)==j] for j in range(d)}
        for a,b in itertools.product(range(d),repeat=2):
            c=d-a-b
            if c<0 or c>=d:continue
            for u,dt in I[a]:
                for v,et in I[b]:
                    uv=addtuple(u,v)
                    for w,ft in I[c]:
                        W[addtuple(uv,w)]+=np.einsum('ni,nj,nk->ijk',dt[:,0],et[:,1],ft[:,2],optimize=False)
        complete=0
        for u,w in W.items():
            w=w.reshape(512)%P0;q=np.zeros(384,dtype=np.int64)
            for k,r,h in pl:
                if w[k]:
                    x=w[k];w=(w-x*r)%P0;q=(q-x*h)%P0
            if np.any(w):continue
            q=(q-q[ix]@Vi)%P0
            assert np.all(q[ix]==0);B[u]=q;complete+=1
        print('degree',d,'monomials',len(W),'lifted',complete,'seconds',round(time.monotonic()-t,3),flush=True)
        for u in W:
            if u in B:C[u]=pack(B[u])
        if complete!=len(W):break
    return B
def densepade(S,deg,nmax=5,dmax=4):
    co=sorted(S,key=lambda i:(sum(i),i));U={i:j for j,i in enumerate(co)}
    N=len(co);s=np.asarray([S[i] for i in co],dtype=np.int64)
    degs=np.asarray([sum(i) for i in co]);A=np.zeros((N,sum(1 for i in co if sum(i)<=dmax)),dtype=np.int64)
    for i,u in enumerate(co):
        for j,v in enumerate(co[:A.shape[1]]):
            w=tuple(x-y for x,y in zip(u,v))
            if min(w)>=0:A[i,j]=s[U[w]]
    for size in range(nmax+dmax+1):
        for d in range(min(size,dmax)+1):
            n=size-d
            if n>nmax or max(n,d)+2>deg:continue
            L=sum(degs<=d);M=sum(degs>n)
            bb=np.copy(A[degs>n,:L])
            # Solve all constraints using q0 = 1. Ignore free solutions except identically polynomial.
            p=0;inds=[]
            for j in range(1,L):
                if p>=M:break
                ids=np.flatnonzero(bb[p:,j])
                if not len(ids):continue
                k=p+ids[0];bb[[p,k]]=bb[[k,p]]
                bb[p]=(bb[p]*pow(int(bb[p,j]),-1,P0))%P0
                ind=np.flatnonzero(bb[:,j]);ind=ind[ind!=p]
                bb[ind]=(bb[ind]-bb[ind,j,None]*bb[p][None,:])%P0
                inds.append(j);p+=1
            if np.any(bb[p:,0]):continue
            if p<L-1:continue
            q=np.zeros(L,dtype=np.int64);q[0]=1;q[inds]=-bb[:p,0]%P0
            q0={u:int(x) for u,x in zip(co,q) if x}
            t=A[:,:L]@q%P0
            assert not np.any(t[degs>n]);p0={u:int(x) for u,x in zip(co,t) if x}
            return n,d,p0,q0
def check_rat_chart(name,ix,K,V):
    count=Counter();bad=[];rep={}
    for i in range(384):
        S={u:v[i] for u,v in V.items() if sum(u)<=K}
        r=densepade(S,K,nmax=min(5,K-2),dmax=min(4,(K-2)//2+1))
        if (i+1)%64==0:print('coordinate',i+1,'reconstructed so far',sum(count.values()),flush=True)
        if r:
            n,d,p,q=r;count[n,d]+=1
            key=str(tuple(sorted(q.items())));rep.setdefault(key,[q,[]])[1].append(i)
        else:bad.append(i)
    print('F_p rational reconstruction heuristic',P0,ix,K,'successful',sum(count.values()),'types',count,'failures',len(bad),'denominators',len(rep),flush=True)
    return dict(bad=bad,denominator_reps=[[{','.join(map(str,u)):v for u,v in q.items()},ix] for q,ix in rep.values()])
def main(n,ix,K):
    V=chart(n,ix,K)
    fn=D/(n+('_gauged_AC' if os.environ.get('FMM_TERM_GAUGE') else '')+'_residual_physical_chart_mod'+str(P0)+'_'+'_'.join(map(str,ix))+'.json')
    fn.write_text(json.dumps({'prime':P0,'indices':ix,'values':{','.join(map(str,u)):v.tolist() for u,v in V.items()}},separators=(',',':'))+'\n')
    r=check_rat_chart(n,ix,K,V)
    (fn.with_name(fn.stem+'_pade.json')).write_text(json.dumps(r,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',[int(x) for x in sys.argv[2].split(',')] if len(sys.argv)>2 else [49,0,32,1],int(sys.argv[3]) if len(sys.argv)>3 else 8)
