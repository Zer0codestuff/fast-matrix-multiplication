"""Finite exact dyad-span obstructions for the rectangular 4×2×5 F2 tensor."""
from pathlib import Path
import argparse, itertools, json, time
from binary425_D109_single_axis_tangent import D,bits,calc,target,solve_lin
from binary425_D110_mixed_slot_screen import insert,rem

def pair(x,y,dy):
    return sum(y<<(i*dy) for i in bits(x))
def canon_basis(X):
    B={}
    for x in X:insert(B,x)
    return B
def cols_with_reps(X):
    B={}
    for j,x in enumerate(X):
        u=1<<j
        while x:
            k=x.bit_length()-1
            q=B.get(k)
            if q is None:B[k]=(x,u);break
            x^=q[0];u^=q[1]
    return B
def rep(B,x):
    r=0
    while x:
        k=x.bit_length()-1
        z=B.get(k)
        if z is None:return None
        x^=z[0];r^=z[1]
    return r
def physical_slices(h,i,j):
    X=[0]*D[h]
    for q in bits(target):
        v,z=divmod(q,D[2]);x,y=divmod(v,D[1]);L=(x,y,z)
        X[L[h]]^=1<<(L[i]*D[j]+L[j])
    assert len(canon_basis(X))==len(X);return X
def powers(B):
    K=[0]
    for b in B:K += [b^v for v in K]
    return K
def value(T,a,b,g):
    return sum((1<<j) for j in g)
def rank1_catalog(S,i,j):
    table=[[rem(S,pair(1<<p,1<<q,D[j])) for q in range(D[j])] for p in range(D[i])]
    v=[0]*D[j];x=0;out=[]
    for a in range(1,1<<D[i]):
        k=(a&-a).bit_length()-1;x^=1<<k
        v=[u^z for u,z in zip(v,table[k])]
        _,K,_=solve_lin(v,0)
        for y in powers(K)[1:]:out.append((x,y,pair(x,y,D[j])))
    return out
def quick_rank(n,J):
    P={}
    for e in J:
        while e:
            p=e.bit_length()-1
            if p not in P:P[p]=e;break
            e^=P[p]
        if len(P)==n:return n
    return len(P)
def build(R,X,h,i,j):
    Z=cols_with_reps([z for x,y,z in R]);idx=[rep(Z,x) for x in X]
    assert all(i0 is not None for i0 in idx)
    W=[0]*len(R)
    for k,i0 in enumerate(idx):
        for j0 in bits(i0):W[j0]|=1<<k
    Y=[]
    for r,w in zip(R,W):
        if not w:continue
        L=[0]*3;L[h]=w;L[i]=r[0];L[j]=r[1];Y.append(tuple(L))
    assert calc(Y)==target
    return Y
def analyze(T,h,maxq):
    i,j=sorted((x for x in range(3) if x!=h),key=lambda a:D[a])
    dq=D[j];S=canon_basis(pair(t[i],t[j],dq) for t in T);s=len(S)
    X=physical_slices(h,i,j);Xb=canon_basis(X)
    assert all(rem(S,x)==0 for x in X)
    R=rank1_catalog(S,i,j)
    Q=canon_basis(rem(Xb,z) for a,b,z in R);B=cols_with_reps(list(Q.values()))
    q=len(B);nr=len(R)
    assert q==s-len(X) and quick_rank(s,[z for a,b,z in R])==s
    codes=[rep(B,rem(Xb,z)) for a,b,z in R];assert all(c is not None for c in codes)
    info={'axis_output':h,'pair_axes':[i,j],'span_rank':s,'output_rank':len(X),'quotient_rank':q,'rank_one_dyads':nr,'catalog':[list(x) for x in R]}
    if s<33:
        info['terms']=build(R,X,h,i,j);return info
    if q>maxq:
        info['status']='catalog computed; hyperplane budget not used';return info
    if q<=17:
        C={}
        nH=0
        for a in range(1,1<<q):
            keep=[rr for v,rr in zip(codes,R) if not (a&v).bit_count()%2]
            if len(keep)<len(X):continue
            nH+=1
            Qr=canon_basis(z for x,y,z in keep)
            if all(rem(Qr,x)==0 for x in X):
                Y=build(keep,X,h,i,j);assert len(Y)<=32
                info.update({'status':'exact rank≤32','hyperplane_functional':a,'terms':Y});return info
        info.update({'status':'all hyperplanes excluded','tested_hyperplanes':(1<<q)-1,'hyperplanes_with_enough_dyads':nH})
    else:
        # Keep a reversible compact replay for a large q, rather than evaluating all 2^q in Python.
        lines=[f'{s} {q} {len(X)} {len(R)}']+[str(x) for x in X]+[f'{code} {z}'for code,(_,_,z) in zip(codes,R)]
        info.update({'status':'catalog ready','raw_hyperplane_input':'\n'.join(lines)+'\n'})
    return info
def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--axes',nargs='*',type=int,default=[0,1,2]);p.add_argument('--maxq',type=int,default=25);a=p.parse_args()
    J=json.loads(a.input.read_bytes());R=[]
    for k,row in enumerate(J['pool']):
        T=[tuple(t)for t in row['terms']];assert calc(T)==target
        for h in a.axes:
            t=time.time();z=analyze(T,h,a.maxq);z.update({'seed':k,'elapsed':time.time()-t})
            if 'raw_hyperplane_input' in z:
                file=a.output.with_suffix(f'.s{k}.a{h}.txt');file.write_text(z.pop('raw_hyperplane_input'));z['raw_hyperplane_input']=str(file)
            R.append(z);a.output.write_text(json.dumps({'shape':[4,2,5],'input':str(a.input),'results':R},indent=2)+'\n')
            print({k:v for k,v in z.items() if k not in ('catalog','terms')},flush=True)
            if 'terms' in z:return
if __name__=='__main__':main()
