#!/usr/bin/env python3
"""Second-order graph jets of one mixed extra dyad, using exact field constraints."""
from fmm_F818_masked5_mixed_extra_pair_graph_scout import *

def lines(extra,p,large):
    out=[]
    base=[[int(i==j)for i in range(4)]for j in range(4)]
    base+=[[1,0,0,-1]]
    s=head(S.shifted(extra,-S.val(extra)))
    base.append([s.get(i,0)for i in (11,12,21,22)])
    if large:
        base.extend([[1,1,0,0],[1,-1,0,0],[0,0,1,1],[0,0,1,-1],[1,0,1,0],[0,1,0,1],[1,0,-1,0],[0,1,0,-1]])
    for r in base:
        v=next(x for x in r if x%p)
        z=tuple(x*pow(v,-1,p)%p for x in r)
        if z not in out:out.append(z)
    return out

def main(p,cap,offset,sample,large=False):
    tape=[[mod(f,p)for f in t] for t in X13]
    Q,G,W,info=basis_old(tape,p,32)
    H=np.array([[head(c).get(i,0)for c in Q] for i in range(32)],dtype=np.int64)
    oldW=H@W%p
    rng=Random(819); best=-1; seen=0;good=0;r2=0
    for h,(A,B,tag) in enumerate(gen(tape,H,p,offset+cap,rng)[offset:],offset):
        N=tape+[[A,B,{}]]
        try:
            Q,G,W,info=basis_old(N,p,32)
        except (ValueError,AssertionError):
            continue
        seen+=1
        sites,E,L=data(N,G,W,p,-2,7,-2)
        d=len(sites);k=14
        J=E[-2] if -2 in E else np.zeros((4,k,d),dtype=np.int64)
        I=E[-1] if -1 in E else np.zeros((4,k,d),dtype=np.int64)
        V=E[0] if 0 in E else np.zeros((4,k,d),dtype=np.int64)
        bad=[a.reshape(-1,d) for e,a in E.items() if e<-2]
        Jw=np.array([W.T@a for a in J])%p
        Iw=np.array([W.T@a for a in I])%p
        for line in lines(B,p,large):
            P=project_short(line,p)
            qJ=(P@J.reshape(4,-1)%p).reshape(-1,d)
            qI=(P@Iw.reshape(4,-1)%p).reshape(-1,d)
            con=np.vstack(bad+[qJ,qI,Jw.reshape(-1,d)])
            _,b0,piv=lsys(con,np.zeros((con.shape[0],0),dtype=np.int64),p)
            T=np.vstack([J.reshape(-1,d),I.reshape(-1,d),V.reshape(-1,d)])@b0%p
            _,_,piv=lsys(T,np.zeros((T.shape[0],0),dtype=np.int64),p)
            T=T[:,piv];b0=b0[:,piv]
            m=len(piv)
            for vec in list(np.eye(m,dtype=np.int64))+[np.array([rng.randrange(p)for _ in range(m)],dtype=np.int64)for i in range(sample)]:
                M=(T@vec%p).reshape(3,4,14)
                if not np.any(M[0]):continue
                _,ker,_=lsys(M[0],np.zeros((4,0),dtype=np.int64),p)
                Z=np.column_stack([line,M[1]@ker%p])
                z=rank(Z,p)
                r2+=1
                if z>best:
                    best=z;print(json.dumps(dict(idx=h,kind=tag,leading_rank=z,seen=seen,line=line)),flush=True)
                if z<2:continue
                y=lsys(M[0],-M[1]@W%p,p)
                assert y is not None
                W1=y[0]
                res=(M[2]@W+M[1]@W1)%p
                for ii in (0,2):
                    Targ=np.eye(4,dtype=np.int64)[:,ii:ii+2]
                    if lsys(Z,np.hstack([Targ,res]),p) is None:continue
                    xx=b0@vec%p
                    shifts={(i,e):int(x)for (i,e),x in zip(sites,xx)if x}
                    Hh=val_col(instantiate(N,shifts,p),p,36,32)
                    tar=np.zeros((36,10),dtype=np.int64);tar[:32,:8]=oldW;tar[32:,-2:]=Targ
                    if Hh is None or lsys(Hh,tar,p) is None:
                        raise ValueError(('failed independent verification',h,tag,ii,z))
                    ans=dict(HIT=True,old_row=ii//2+1,leading_rank=z,tag=tag,line=line,
                         extra=[list((i,e,x)for (i,e),x in f.items())for f in N[-1][:2]],
                         shifts=[(i,e,x)for (i,e),x in shifts.items()],p=p)
                    print(json.dumps(ans),flush=True);return
    print(json.dumps(dict(HIT=False,p=p,seen=seen,best=best,full_candidates=r2,offset=offset,cap=cap)),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('p',type=int);a.add_argument('cap',type=int);a.add_argument('--offset',type=int,default=0);a.add_argument('--sample',type=int,default=3);a.add_argument('--large',action='store_true')
    z=a.parse_args();main(z.p,z.cap,z.offset,z.sample,z.large)
