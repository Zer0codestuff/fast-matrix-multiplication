"""E10: recover transported pair dependencies in the ordinary-orbit quotient."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from math import gcd,isqrt,lcm
import json,sys
import numpy as np
from five_cut_transport import get_seed,construct_prefix,cut_recipe,labels,symbolic,merge_two,replay
from paired_permutation_audit import original_indices

HERE=Path(__file__).resolve().parent


def as_tuple(x): return tuple(as_tuple(v) for v in x) if isinstance(x,list) else x


def active_order(label,d):
    part,v,slot=label
    def rec(V):
        seen={};out=[]
        for i in V:
            if i<5:out.append('f'+str(i))
            elif i==d-1:out.append('L')
            elif i==d:out.append('X')
            else:
                if i not in seen:seen[i]=len(seen)
                out.append('v'+str(seen[i]))
        return tuple(out),list(seen)
    if part=='triangle_cube':return min(rec(v[k:]+v[:k]) for k in range(3))[1]
    return rec(v)[1]


def role_perm(ids,d,a,b):
    active=list(range(5,d-1));P=dict(zip(a,b))
    P.update(zip([x for x in active if x not in a],[x for x in active if x not in b]))
    P.update({i+d:j+d for i,j in list(P.items())})
    return [np.array([L.index(P.get(i,i)) for i in L]) for L in ids]


def raw_sign(M,N):
    k=int(np.flatnonzero(M)[0]);x=int(M.ravel()[k]);y=int(N.ravel()[k]);
    if x==y:assert np.array_equal(M,N);return 1
    assert x==-y and np.array_equal(M,-N)
    return -1


def classes(work,d,rem,j,meta):
    names=labels(d);sym=[symbolic(a,d) for a in names];S=defaultdict(list)
    for i,k in enumerate(map(int,work.ids)):S[sym[k]].append(i)
    wanted=[as_tuple(x[0]) for x in meta['support']];piv=as_tuple(meta['pivot_symbol'])
    assert len(S[piv])==1
    out=[];r=(j+1)%3;s=(j+2)%3
    for k in wanted:
        G=S[k];assert G,('missing orbit',k)
        ii=G[0];x0,y0=work.factors[r][ii],work.factors[s][ii]
        a=active_order(names[int(work.ids[ii])],d)
        signs=[]
        for i in G:
            b=active_order(names[int(work.ids[i])],d)
            if i==ii:
                signs.append(1);continue
            M=role_perm(rem,d,a,b)
            sign=raw_sign(x0,work.factors[r][i][np.ix_(M[r],M[s])])
            sign*=raw_sign(y0,work.factors[s][i][np.ix_(M[s],M[j])])
            signs.append(sign)
        out.append((k,G,signs))
    return out, wanted.index(piv)


def canon_pair_map(rem,d,r,s):
    dims=list(map(len,rem));aa=dims[r]*dims[s];bb=dims[s]*dims[(s+1)%3]
    I=np.repeat(np.arange(aa,dtype=np.int32),bb);J=np.tile(np.arange(bb,dtype=np.int32),aa)
    slots=[I//dims[s],I%dims[s],J//dims[(s+1)%3],J%dims[(s+1)%3]]
    roles=[r,s,s,(s+1)%3];prev=[];canon=[];cnt=np.zeros_like(I)
    for v,z in zip(slots,roles):
        arr=np.array(rem[z],dtype=np.int32);old=arr[v]
        act=(old<2*d)&(old%d>=5)&(old%d<d-1)
        lab=np.where(act,old%d,-1);colour=np.minimum(old//d,1)
        j=cnt.copy();new=act.copy()
        for a,b in prev:
            same=(lab==a)&act;j=np.where(same,b,j);new &= ~same
        cnt+=new
        Q=np.array([[rem[z].index(i+c*d) for i in range(5,d-1)] for c in range(2)],dtype=np.int32)
        cc=np.where(act,Q[colour,np.minimum(j,d-7)],v)
        prev.append((lab,j));canon.append(cc)
    code=(canon[0]*dims[s]+canon[1])*bb+canon[2]*dims[(s+1)%3]+canon[3]
    _, mapping=np.unique(code,return_inverse=True)
    return mapping.astype(np.int32).reshape(aa,bb),int(mapping.max())+1


def samples(work,j,C,M):
    r=(j+1)%3;s=(j+2)%3;out=[]
    for _,G,sg in C:
        a=work.factors[r][G[0]].ravel();b=work.factors[s][G[0]].ravel()
        ia=np.flatnonzero(a);ib=np.flatnonzero(b)
        out.append((a[ia],b[ib],M[np.ix_(ia,ib)].ravel(),len(G)))
    return out


def fixed_residue(work,j,C,meta,ip):
    raw={as_tuple(k) for k in meta['drop_symbols']};i0=C[ip][1][0]
    z0=work.factors[j][i0].ravel();k=int(np.flatnonzero(z0)[0]);norm=work.weights[i0]*int(z0[k]);
    dic={ip:F(1)}
    for u,(name,indices,sg) in enumerate(C):
        if u==ip or name not in raw:continue
        assert len(indices)==1
        i=indices[0];vv=work.factors[j][i].ravel();v=int(vv[k]);assert v
        assert np.array_equal(vv.astype(object)*int(z0[k]),z0.astype(object)*v)
        dic[u]=F(work.weights[i]*v,norm*sg[0])
    assert len(dic)==len(raw)
    return dic


def modular(cols,dim,p,fix):
    free=[j for j in range(len(cols)) if j not in fix]
    A=np.empty((dim,len(free)),dtype=np.int64);b=np.zeros(dim,dtype=np.int64)
    cc=0
    for k,(a,c,q,degree) in enumerate(cols):
        coeff=np.multiply.outer(a%p,c%p).ravel()%p
        v=np.bincount(q,weights=coeff,minlength=dim).astype(np.int64)
        v=v*degree%p
        if k in fix:
            x=fix[k];b=(b-v*((x.numerator*pow(x.denominator,-1,p))%p))%p
        else:A[:,cc]=v;cc+=1
    rows=np.flatnonzero((A!=0).any(axis=1)|(b!=0))
    return A[rows],b[rows],free


def echelon(A,b,p):
    M=np.column_stack((A,b));m,n=A.shape;k=0;C=[]
    for i in range(n):
        valid=np.flatnonzero(M[k:,i]);
        if not len(valid):continue
        t=k+int(valid[0]);M[[t,k]]=M[[k,t]]
        M[k,i:]=M[k,i:]*pow(int(M[k,i]),-1,p)%p
        if k+1<m:
            X=M[k+1:,i].copy();ix=np.flatnonzero(X)
            M[k+1+ix,i:]=(M[k+1+ix,i:]-X[ix,None]*M[k,i:])%p
        k+=1;C.append(i)
        if k==m:break
    if np.any(M[k:,-1]):return None,C
    x=np.zeros(n,dtype=np.int64)
    for u in range(k-1,-1,-1):
        i=C[u];x[i]=(M[u,-1]-np.dot(M[u,i+1:-1],x[i+1:]))%p
    return x,C


def short_solve(A,b,p):
    m,n=A.shape;rows=np.argsort(np.count_nonzero(A,axis=1));sel=set(map(int,rows[:min(m,n+32)]))
    for t in range(12):
        ix=sorted(sel);x,C=echelon(A[ix],b[ix],p)
        if x is None:return None,C,len(ix)
        diff=np.flatnonzero((A@x-b)%p)
        if not len(diff):return x,C,len(ix)
        sel.update(map(int,diff[:128]))
    x,C=echelon(A,b,p)
    return x,C,m


def recon(x,n):
    x%=n
    if not x:return F(0)
    bound=isqrt(n//2);a,b=n,x;u,v=0,1
    while b>bound:
        q=a//b;a,b=b,a-q*b;u,v=v,u-q*v
    if not v or abs(v)>bound or gcd(b,v)!=1 or (b-x*v)%n:return None
    return F(b,v)


def primes():
    j=10000019
    while True:
        if all(j%k for k in range(3,isqrt(j)+1,2)):yield j
        j+=2


def recover(work,j,C,meta,ip,M,dim):
    fix=fixed_residue(work,j,C,meta,ip)
    print('fixed relations',[(C[t][0],str(v)) for t,v in fix.items()],flush=True)
    cols=samples(work,j,C,M)
    last=None;U=1;state=None
    for trial,p in enumerate(primes()):
        if trial>=9:break
        if any(v.denominator%p==0 for v in fix.values()):continue
        A,b,free=modular(cols,dim,p,fix)
        v,C0,lenrows=short_solve(A,b,p)
        print('prime',p,'matrix',A.shape,'columns',len(C0),'rows',lenrows, 'solved',v is not None,flush=True)
        if v is None:
            if last is None:raise ArithmeticError('orbit support inconsistent under this prime')
            continue
        if last is not None and last!=C0:continue
        last=C0;vv=list(map(int,v))
        if state is None:state=vv;U=p
        else:
            inv=pow(U,-1,p);state=[a+U*((b-a)*inv%p) for a,b in zip(state,vv)];U*=p
        if U.bit_length()<48:continue
        f=[recon(q,U) for q in state]
        if any(q is None for q in f):continue
        answer=fix|dict(zip(free,f));den=lcm(*(q.denominator for q in answer.values()))
        rel=[]
        for i,(_,group,signs) in enumerate(C):
            w=answer[i]
            if w:
                rel.extend([[x,int(w*den)*s] for x,s in zip(group,signs)])
        print('rational lift modulus bits',U.bit_length(),'common denom',den,'terms',len(rel),flush=True)
        try:
            replay.check_relation(work.factors[j-2],work.factors[j-1],dict(rel))
        except ArithmeticError:
            print('rational lift fails exact check; continue CRT',flush=True);continue
        return dict(factor=j,pivot=C[ip][1][0],relation=sorted(rel)),len(free)-len(C0)
    raise ArithmeticError('no rational lift certified')


def go(d):
    S,R=get_seed();steps=cut_recipe(d,S);work=construct_prefix(d,steps)
    print('cut prefix',work.rank,flush=True)
    ref=json.load(open(HERE/'five-cut-relations-m9.json'))['relations']
    rem=original_indices(dict(n=2*d,steps=steps,shape=list(work.shape)))
    for k,rel in enumerate(ref):
        j=rel['factor']; C,ip=classes(work,d,rem,j,rel)
        print('pair',j,'orbits',len(C),'covered terms',sum(map(lambda z:len(z[1]),C)),'negative',sum(s==-1 for z in C for s in z[2]),flush=True)
        M,dim=canon_pair_map(rem,d,(j+1)%3,(j+2)%3)
        rec,free=recover(work,j,C,rel,ip,M,dim)
        del M
        expect=work.rank-len(rel['drop_symbols']);step=dict(reduce=[rec],rank=expect)
        work=replay.reduce_group(work,step);steps.append(step)
        print('after',j,work.rank,'free mod vars',free,flush=True)
        if k==0:
            work=merge_two(work)
            steps.append(dict(reduce=[dict(factor=1,pivot=1,relation=[[1,-1],[13,1]]),dict(factor=1,pivot=7,relation=[[7,-1],[19,1]])],rank=work.rank))
            print('merge rank',work.rank,flush=True)
    base='x'.join(map(str,work.shape))+f'_m{work.rank}_Q_orbit_transport'
    (HERE/(base+'.recipe.json')).write_text(json.dumps(dict(n=2*d,steps=steps,shape=list(work.shape),rank=work.rank),indent=2))
    work.write(HERE/(base+'.txt.gz'))
    print('wrote',base,flush=True)


if __name__=='__main__':go(int(sys.argv[1]))
