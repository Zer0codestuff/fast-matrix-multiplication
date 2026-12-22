"""Upper triangular scalar pencil extensions, exact mod-p exploratory rank scout."""
from F730_triangular_linear_rank_scout import *
from F732_public_bounded_rank_atlas_scout import get
from itertools import combinations_with_replacement
from fractions import Fraction
from pathlib import Path
C=2
VARS=[0,1,3]
def pencil(L,R):
    r,m=L[0].shape;w=R[0].shape[0]
    M=np.zeros((4,r+w,r+m),dtype=np.int64)
    M[C,:r,:r]=np.eye(r,dtype=np.int64)
    for k,j in enumerate(VARS):M[j,:r,r:]=L[k];M[j,r:,:r]=R[k]
    return M,r
def fixture(files):
    for f in files:
        j=json.load(open(f));j=j.get('best',j);L=np.asarray(j['L'],dtype=np.int64);R=np.asarray(j['R'],dtype=np.int64)
        M,r=pencil(L,R);yield f,M,r

def constraints(A,ra,B,rb):
    na=A.shape[1];mb=B.shape[2];wa=na-ra;ub=mb-rb
    mons={k:i for i,k in enumerate(combinations_with_replacement(range(4),3))}
    T=np.zeros((len(mons),wa,ub,4,na,mb),dtype=np.int64)
    # polynomial c^2 X_br - c R_A X_tr - c X_bl L_B + R_A X_tl L_B
    z=lambda *l:T[mons[tuple(sorted(l))]]
    Iw=np.eye(wa,dtype=np.int64);Iu=np.eye(ub,dtype=np.int64)
    for k in range(4):
        z(C,C,k)[:,:,k,ra:,rb:]+=np.einsum('ip,jq->ijpq',Iw,Iu)
        for i in VARS:
            z(C,i,k)[:,:,k,:ra,rb:]-=np.einsum('ip,jq->ijpq',A[i,ra:,:ra],Iu)
        for j in VARS:
            z(C,k,j)[:,:,k,ra:,:rb]-=np.einsum('ip,qj->ijpq',Iw,B[j,:rb,rb:])
        for i,j in itertools.product(VARS,VARS):
            z(i,k,j)[:,:,k,:ra,:rb]+=np.einsum('ip,qj->ijpq',A[i,ra:,:ra],B[j,:rb,rb:])
    rows=T.reshape(-1,4*na*mb)
    return rows[np.any(rows%P,axis=1)]

def ev(A,typ):
    a,b,c,d=A; z=np.zeros(a.shape,dtype=np.int64)
    return np.block([[a,b],[c,d]]) if typ=='core' else np.block([[a,b,d],[c,d,z],[z,z,c]])
def transfer(A,B,X,typ):
    LA=ns(ev(A,typ).T);KB=ns(ev(B,typ)).T
    return np.array([LA@ev(z,typ)@KB%P for z in X])
def main():
    H=[]
    for f,M,r in fixture(['F730-canonical-one-relation-21of5.json','F730-canonical-one-relation-33of8.json','F730-triangular-linear-rank-scout.json']):
        H.extend([(f,M,r),(f+'T',M.transpose(0,2,1).copy(),r)])
    # Rank 3: degree-one Koszul on a four-dimensional evaluation space.
    from F732_public_bounded_rank_atlas_scout import wedge
    Q=wedge(4)
    for name,Qx in [('wedge4',Q),('wedge4T',Q.transpose(0,2,1).copy())]:
        pr,pc=np.nonzero(Qx[C])
        rp=list(pr)+[i for i in range(Qx.shape[1]) if i not in pr]
        cp=list(pc)+[i for i in range(Qx.shape[2]) if i not in pc]
        Qx=Qx[:,rp,:][:,:,cp].copy()
        for i in range(3):Qx[:,i,:]*=Qx[C,i,i]
        H.append((name,Qx,3))
    for name,Qx,r in H:
        T=np.zeros(Qx[C].shape,dtype=np.int64);T[:r,:r]=np.eye(r,dtype=np.int64)
        assert np.all((Qx[C]-T)%P==0),name
        assert np.all(Qx[VARS,:r,:r]%P==0) and np.all(Qx[VARS,r:,r:]%P==0),name
        for i in VARS:
            for j in VARS:
                assert np.all((Qx[i,r:,:r]@Qx[j,:r,r:]+Qx[j,r:,:r]@Qx[i,:r,r:])%P==0),name
    rng=np.random.default_rng(741);out=[]
    for (f,A,ra),(g,B,rb) in itertools.product(H,H):
        if A.shape[1]*B.shape[2]*4>1600:continue
        L=constraints(A,ra,B,rb);X=ns(L).reshape(-1,4,A.shape[1],B.shape[2])
        M=[transfer(A,B,X,typ)for typ in ('core','mask')]
        r=ra+rb;base=[rank(ev(A,t))+rank(ev(B,t)) for t in ('core','mask')]
        best=base.copy(); bestz=[None,None]
        Zs=list(np.eye(len(X),dtype=np.int64))+[rng.integers(-2,3,size=len(X),dtype=np.int64) for i in range(25)]
        for z in Zs:
            for j,m in enumerate(M):
                if not(m.size and np.any(m)):continue
                h=base[j]+rank(np.einsum('i,ijk->jk',z,m))
                if h>best[j]:best[j]=h;bestz[j]=z.tolist()
        o=dict(f=f,g=g,base=base,best=best,r=r,ratio=[str(Fraction(s,r)) for s in best],dim=len(X),margins=[best[0]-3*r,best[1]-4*r])
        if (min(o['margins'])>=0 and max(o['margins'])>0) or best[0]>3*r:
            print('WIN',o,flush=True)
            o.update(X=[(np.einsum('i,iajk->ajk',z,X)%P).tolist() if z is not None else None for z in bestz])
        else:print('case',o,flush=True)
        out.append(o)
    json.dump(out,open('F741-bounded-rank-extensions-scout.json','w'),indent=2,sort_keys=True)
if __name__=='__main__':main()
