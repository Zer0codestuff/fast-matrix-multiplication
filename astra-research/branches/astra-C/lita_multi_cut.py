"""Simultaneous LITA cuts; exact substitution after prime-field pivot selection."""
import sys,itertools,json,math,gzip
from pathlib import Path
from fractions import Fraction as F
import numpy as np
P=Path(__file__).resolve().parent
OLD=next(v for w in P.parents for v in (w,w/'fmm') if (v/'construct.py').exists());sys.path.insert(0,str(OLD));sys.dont_write_bytecode=True
from construct import square,pivots,scaled_inverse,Scheme,read_lita,I64_MAX,magnitude
lo=65521
ref=read_lita(OLD/'.local/ref/lita.py')
def select(B,candidates):
    bas=[];idx=[];cols=[]
    for j in candidates:
        v=B[j].copy()
        for col,row in zip(cols,bas):
            v=(v-v[col]*row)%lo
        z=np.flatnonzero(v)
        if len(z):
            k=int(z[0]);cols.append(k);bas.append(v*pow(int(v[k]),-1,lo)%lo);idx.append(j)
    return idx,cols,bas
def choose(F0,free,desired,alive,variant):
    R,N=F0.shape
    B=F0[:,free]%lo
    idx,cols,bb=select(B,desired)
    lack=len(free)-len(idx);basis=idx[:];n0=len(basis)
    assert lack>=0
    used=[]
    if lack:
        # Project exactly in the finite field using the same reduced span
        # as the eventual rational substitution; use full forms in the score.
        V=F0%lo
        E=[]
        for j,c in zip(idx,cols):
            row=V[j].copy()
            for h,u in E:row=(row-row[h]*u)%lo
            assert row[free[c]]
            h=free[c]
            row=row*pow(int(row[h]),-1,lo)%lo
            V=(V-V[:,[h]]*row)%lo
            E.append((h,row))
        for _ in range(lack):
            z=np.any(V[:,free],axis=1)
            assert np.any(z)
            if variant=='first':
                unit=np.flatnonzero(z&alive)
                q=int(unit[0] if len(unit) else np.flatnonzero(z)[0])
            else:
                # A new pivot kills every form in the same proportional
                # residual class; only not-yet-dead terms generate count.
                ii=np.flatnonzero(z)
                ids=V[ii]
                f=np.argmax(ids!=0,axis=1)
                lead=ids[np.arange(len(ii)),f]
                inv=np.array([pow(int(x),-1,lo) for x in lead],np.int64)
                sig=(ids*inv[:,None])%lo
                packs={}
                for j,u in enumerate(sig):
                    key=u.tobytes()
                    if key not in packs:packs[key]=[]
                    packs[key].append(int(ii[j]))
                group=max(packs.values(),key=lambda g:(sum(alive[j] for j in g),len(g),-g[0]))
                q=group[0]
            nz=np.flatnonzero(V[q,free]); assert len(nz)
            c=int(nz[0]);p=free[c]
            row=V[q]*pow(int(V[q,p]),-1,lo)%lo;V=(V-V[:,[p]]*row)%lo
            seen=0 if variant=='first' else len(group)
            basis.append(q);cols.append(c);used.append((int(q),int(seen)))
    assert len(basis)==len(cols)==len(free)
    assert sorted(cols)==list(range(len(free)))
    return basis,n0,used
def apply(S,coordinates,side,desired,variant):
    x,y=2,0
    if side=='col':x,y=y,x
    Fx,Fy=S.factors[x],S.factors[y]
    if side=='col':Fx,Fy=Fx.transpose(0,2,1),Fy.transpose(0,2,1)
    n=Fy.shape[1];m=Fy.shape[2];leave=[j for j in range(n) if j not in coordinates]
    direct=Fx[:,:,leave]
    active=np.any(direct,axis=(1,2))
    F0=Fy.reshape(S.rank,-1)
    free=[j*m+k for j in coordinates for k in range(m)]
    ids={int(i):j for j,i in enumerate(S.ids)}
    present=[ids[i] for i in desired if i in ids]
    used,n0,extra=choose(F0,free,present,active,variant)
    N,Z=scaled_inverse(F0[np.ix_(used,free)])
    # Exact rational application: int64 only with rigorous bound on absolute sums.
    assert len(used)*magnitude(Z)*magnitude(F0[used])<=I64_MAX
    T=Z@F0[used]
    X=F0[:,free]
    assert N*magnitude(F0)+len(used)*magnitude(X)*magnitude(T)<=I64_MAX
    R=N*F0-X@T
    assert not R[:,free].any() and not R[used].any()
    R=R.reshape(S.rank,n,m)[:,leave,:]
    kept=active & np.any(R,axis=(1,2))
    remain=R[kept];g=np.gcd.reduce(remain,axis=(1,2));remain//=g[:,None,None]
    out=[f[kept] for f in S.factors]
    out[x]=direct[kept];out[y]=remain
    if side=='col':out[x]=out[x].transpose(0,2,1);out[y]=out[y].transpose(0,2,1)
    w=[S.weights[j]*F(int(d),N) for j,d in zip(np.flatnonzero(kept),g)]
    return Scheme(out,w,S.ids[kept]),dict(shape=[q.shape[1] for q in out],rank=len(w),original_pivots_present=len(present),
          from_prescribed=n0,extra=[{'id':int(S.ids[j]),'size':s} for j,s in extra],
          direct_removed=int((~active).sum()),free_removed=int((active&~kept).sum()))
def ranktest(S,marks,s):
    n=S.shape[0];d=n//2
    P=[pivots(n,r)[s] for r in marks]
    I=[j for pp in P for j in pp]
    if not s:F=S.factors[0][:,[d+r for r in marks],:].reshape(S.rank,-1)
    else:F=S.factors[2].transpose(0,2,1)[:,list(marks),:].reshape(S.rank,-1)
    chosen,c,b=select(F%lo,I)
    return len(I)-len(chosen)
def main():
    n,k=map(int,sys.argv[1:3])
    S=square(ref,n);R=list(range(2,2+k));assert R[-1]<n//2-1
    d=n//2
    pres=[pivots(n,r) for r in R]
    E=[ranktest(S,R,s) for s in (0,1)]
    assert E==[k*(k-1)//2]*2
    X,a=apply(S,[d+r for r in R],'row',[x for p in pres for x in p[0]],'greedy')
    Y,b=apply(X,R,'col',[x for p in pres for x in p[1]],'greedy')
    result=dict(n=n,k=k,ranks=[S.rank,X.rank,Y.rank],homogeneous_kernel_defects=E,left=a,right=b)
    print(result,flush=True)
    if len(sys.argv)>3:
        o=P/sys.argv[3]
        with o.open('x') as out:json.dump(result,out,indent=2);out.write('\n')
        Y.write(o.with_suffix('.txt.gz'))
if __name__=='__main__':main()
