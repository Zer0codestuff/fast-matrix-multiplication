#!/usr/bin/env python3
"""A real mixed 14th dyad, beyond pure extra direction in F816."""
from fmm_F816_masked5_first_order_pair_graph_scout import *
from pathlib import Path
import math

def clean(A,p):
    return {i:x%p for i,x in A.items()if x%p}

def val_col(cols,p,rows=36,L=27):
    """Saturate a Laurent polynomial column span and return actual limit basis."""
    P=[clean(c,p)for c in cols];total=0
    for j in range(len(P)):
        x=S.val(P[j])
        if x>28:return None
        P[j]=S.shifted(P[j],-x)
    piv=[];totalshift=0
    for s in range(len(P)):
        hh=head(P[s])
        if not hh:return None
        q=min(hh)
        assert q not in piv
        piv.append(q)
        f={e:x for (i,e),x in P[s].items()if i==q}
        for j in range(s+1,len(P)):
            g={e:x for (i,e),x in P[j].items()if i==q}
            z=prod(P[j],f,p,L);S.add(z,prod(P[s],g,p,L),-1,p)
            x=S.val(z)
            if x>L-totalshift:return None
            P[j]=S.shifted(z,-x);totalshift+=x
    return np.array([[head(c).get(i,0)for c in P] for i in range(rows)],dtype=np.int64)

def data(tape,G,W,p,lo,hi,deg,cut=()):
    P=np.eye(4,dtype=np.int64)
    if cut:P=project_short(cut,p)
    k=len(G);N=(hi-lo+1)*k
    rij=[(i,r)for i in range(k)for r in range(lo,hi+1)]
    E={}
    for h,(i,r) in enumerate(rij):
        B=tape[i][1]
        for (c,e),v in B.items():
            cq=P[:,2*(c//10-1)+(c%10-1)]
            for j,g in enumerate(G):
                for (u,n),w in g.items():
                    if u!=i or n+e+r>0:continue
                    F=E.setdefault(n+e+r,np.zeros((P.shape[0],k,N),dtype=np.int64))
                    F[:,j,h]+=cq*v*w
    E={k:v%p for k,v in E.items()}
    J=np.zeros((P.shape[0],k,N),dtype=np.int64)
    L=[v.reshape(-1,N)for e,v in sorted(E.items())if e<deg]
    V=[np.array([W.T@e for e in E[u]]).reshape(-1,N)%p for u in range(deg,0) if u in E]
    L.extend(V)
    return rij,E,L

def instantiate(tape,shifts,p):
    cols=[]
    for i,(A,B,*_) in enumerate(tape):
        old={(8*(short//10-1)*2+8*(short%10-1)+2*(long//10-1)+(long%10-1),e):v
             for (e,long,short),v in S.ppair(A,B,100,p).items()}
        lam={r:x for (j,r),x in shifts.items()if j==i and x}
        zz=prod({(32+2*(c//10-1)+(c%10-1),e):x for (c,e),x in B.items()},lam,p,100)
        S.add(old,zz,1,p);cols.append(old)
    return cols

def gen(tape,H,p,cap,rng):
    # All actual seed-column heads plus their directly reachable first/second jets.
    base=[]
    for i,(a,b,_) in enumerate(tape):
        base.append((a.copy(),b.copy(),f'actual{i}'))
        u,v=S.val(a),S.val(b)
        for t in (0,1,2):
            A={(i,e-u):x for (i,e),x in a.items()if e<=u+t}
            B={(i,e-v):x for (i,e),x in b.items()if e<=v+t}
            base.append((A,B,f'cut{i}.{t}'))
    # Other discovered rank-one head dyads in the old saturated pair span.
    shorts=[{i:x for (i,e),x in B.items()if e==S.val(B)} for A,B,_ in tape]
    shorts.extend([{i:1}for i in (11,12,21,22)])
    for a,b in product((11,12,21,22),repeat=2):
        if a<b:
            shorts.extend([{a:1,b:1},{a:1,b:p-1}])
    for sh in shorts:
        E=np.zeros((32,8),dtype=np.int64)
        for i,v in sh.items():
            h=2*(i//10-1)+(i%10-1)
            E[h*8:(h+1)*8,:]+=v*np.eye(8,dtype=np.int64)
        _,N,_=lsys(np.hstack([H,-E]),np.zeros((32,0),dtype=np.int64),p)
        U=N[13:]
        for j in range(U.shape[1]):
            b={(10*(i//2+1)+i%2+1,0):int(x)for i,x in enumerate(U[:,j])if x}
            a={(i,0):x for i,x in sh.items()}
            base.append((b,a,'other head'))
    seen=set()
    todo=[]
    for a,b,tag in base:
        key=tuple(tuple(sorted(x.items()))for x in (a,b))
        if key in seen:continue
        seen.add(key)
        todo.append((a,b,tag))
        for mode,dirs in enumerate(((11,12,21,22,31,32,41,42),(11,12,21,22))):
            for m,(e,i) in enumerate(product((1,2,3),dirs)):
                x,y=a.copy(),b.copy();target=x if mode==0 else y
                v=1 if (m+mode)%2 else p-1
                put(target,(i,e),v,p)
                key=tuple(tuple(sorted(s.items()))for s in (x,y))
                if key in seen:continue
                seen.add(key)
                todo.append((x,y,(tag,mode,e,i,v)))
    rng.shuffle(todo)
    return todo[:cap]

def main(p,cap,offset,sample):
    tape=[[mod(f,p)for f in t] for t in X13]
    Q,G,W,info=basis_old(tape,p,32)
    H=np.array([[head(c).get(i,0)for c in Q] for i in range(32)],dtype=np.int64)
    oldW=H@W%p
    rng=Random(818); best=-1; seen=0;good=0
    for h,(A,B,tag) in enumerate(gen(tape,H,p,offset+cap,rng)[offset:],offset):
        N=tape+[[A,B,{}]]
        try:
            Q,G,W,info=basis_old(N,p,32)
        except (ValueError,AssertionError):
            continue
        seen+=1
        sites,E,L=data(N,G,W,p,-1,6,-1)
        if -1 not in E:continue
        d=len(sites); J=E[-1].reshape(4*14,d)
        V=(np.array([W.T@e for e in E[0]])%p).reshape(4*8,d)
        for strong in [0,1]:
            Ls=L+([V] if strong else [])
            Lm=np.vstack(Ls)
            _,B0,piv=lsys(Lm,np.zeros((Lm.shape[0],0),dtype=np.int64),p)
            A0=J@B0%p;V0=V@B0%p
            _,_,piv=lsys(np.vstack([A0,V0]),np.zeros((A0.shape[0]+V0.shape[0],0),dtype=np.int64),p)
            B0=B0[:,piv];A0=A0[:,piv];V0=V0[:,piv]
            d0=len(piv)
            for vec in list(np.eye(d0,dtype=np.int64))+[np.array([rng.randrange(p)for _ in range(d0)],dtype=np.int64)for i in range(sample)]:
                M=(A0@vec%p).reshape(4,14)
                Vx=(V0@vec%p).reshape(4,8)
                z=rank(M,p)
                if z>best:
                    best=z;print(json.dumps(dict(idx=h,kind=tag,leading_rank=z,seen=seen,strong=strong)),flush=True)
                if z<2:continue
                good+=1
                for ii in (0,2):
                    T=np.eye(4,dtype=np.int64)[:,ii:ii+2]
                    if lsys(M,np.hstack([T,Vx]),p) is None:continue
                    xx=B0@vec%p
                    shifts={(i,e):int(x)for (i,e),x in zip(sites,xx)if x}
                    Hh=val_col(instantiate(N,shifts,p),p,36,32)
                    tar=np.zeros((36,10),dtype=np.int64);tar[:32,:8]=oldW;tar[32:,-2:]=T
                    if Hh is None or lsys(Hh,tar,p) is None:
                        raise ValueError(('failed independent verification',h,tag,ii,z))
                    ans=dict(HIT=True,old_row=ii//2+1,leading_rank=z,tag=tag,extra=[list((i,e,x)for (i,e),x in f.items())for f in N[-1][:2]],shifts=[(i,e,x)for (i,e),x in shifts.items()],p=p)
                    print(json.dumps(ans),flush=True);return
    print(json.dumps(dict(HIT=False,p=p,seen=seen,best=best,rank2_candidates=good,offset=offset,cap=cap)),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('p',type=int);a.add_argument('cap',type=int);a.add_argument('--offset',type=int,default=0);a.add_argument('--sample',type=int,default=9)
    z=a.parse_args();main(z.p,z.cap,z.offset,z.sample)
