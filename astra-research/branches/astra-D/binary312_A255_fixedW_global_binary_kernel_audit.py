"""Replay full fixed-W F2 tangent basis and find nonlinear binary endpoints."""
from binary312_trade_census import *
from binary312_all_pair_segre import Linear
from binary312_patch_relations import reduce
from binary312_pair_dep import pair,Quotient
from array import array
from struct import unpack_from
from hashlib import sha256
from itertools import combinations

def tens(a,b,c):
    return sum(c<<((i*63+j)*63)for i,j in product(bits(a),bits(b)))
def fetch(path):
    P=Path(path).read_bytes();num,n=unpack_from('<ii',P);o=8
    L=list(unpack_from('<'+str(3*n)+'i',P,o));J=list(zip(L[::3],L[1::3],L[2::3]))
    o+=12*n;A=array('H');A.frombytes(P[o:]);assert len(A)==num*n
    Q=[]
    for i in range(num):
        z={}
        for k,r in enumerate(A[i*n:(i+1)*n]):
            if r:
                j,h,q=J[k]
                t=z.setdefault(j,[0,0]);t[h]^=1<<q
        Q.append(z)
    return Q,sha256(P).hexdigest()
def tail(T,B):
    r=0
    for i,(a,b)in B.items():
        w=T[i][2]
        if a and b:r^=tens(a,b,w)
    return r
def line(T,B):
    r=0
    for i,(a,b)in B.items():
        u,v,w=T[i]
        if a:r^=tens(a,v,w)
        if b:r^=tens(u,b,w)
    return r
def mergeD(A,B):
    Q={j:(t[0],t[1])for j,t in A.items()}
    for j,(u,v)in B.items():
        w,z=Q.pop(j,(0,0));p=(u^w,v^z)
        if any(p):Q[j]=p
    return Q
def extQ(T,B,D):
    r=0
    for i in B.keys()&D.keys():
        a,b=B[i];u,v=D[i];w=T[i][2]
        if a and v:r^=tens(a,v,w)
        if u and b:r^=tens(u,b,w)
    return r
def columns(Q,part):
    sel=range(275)if part==0 else range(275,313)
    S=[]
    for z in Q:
        t=0
        for j,(u,v)in z.items():
            if j in sel:t|=(u|(v<<49))<<(112*j)
        S.append(t)
    return len(Linear(S).p)
def pair_drop(T):
    n=len(T)
    for h in range(3):
        F={};rel=None
        for j,t in enumerate(T):
            z=pair(t,h);u=1<<j
            while z:
                s=z.bit_length()-1;q=F.get(s)
                if q is None:F[s]=(z,u);break
                z^=q[0];u^=q[1]
            else:rel=u;break
        if rel is None:continue
        L=list(bits(rel));j=L[0]
        Q=list(T);u0=T[j][h]
        for k in L[1:]:
            x=list(Q[k]);x[h]^=u0;Q[k]=tuple(x)
        Q.pop(j);E=reduce(Q)
        assert exact(E)==target
        return h,L,E
def run(opt):
    T=load_all()[0];assert exact(T)==target
    Q,sha=fetch('binary312_A255_fixedW_global_2_rankstats.txt.kernel')
    assert all(not line(T,B)for B in Q)
    J=columns(Q,0);K=columns(Q,1);N=len(Q)
    h=Counter();L=[]
    for i,v in enumerate(Q):
        a,b=sum(j<275 for j in v),sum(j>=275 for j in v)
        h[a,b]+=1
        L.append(tail(T,v))
    print('nullity',N,'projected old/new',J,K,'cross quotient',J+K-N,'basis nonlinear',sum(bool(t)for t in L),flush=True)
    U=Counter();R=[];W=[];novel=set(T);seen=set()
    def probe(D,via):
        if not D:return False
        key=tuple(sorted((j,tuple(t))for j,t in D.items()))
        if key in seen:return False
        seen.add(key)
        P=list(T)
        for j,(u,v)in D.items():E=list(P[j]);E[0]^=u;E[1]^=v;P[j]=tuple(E)
        assert exact(P)==target
        novel.update(t for t in P if all(t))
        E=reduce(P)
        U['reachable']+=1
        if max(max(Counter(t[g]for t in E).values())for g in range(3))>=5:
            U['>=5 repeated']+=1
            if len(R)<64:R.append(dict(route=via,factors=P))
        if len(E)<313:
            W.append(dict(route=via,new=len(E),scheme=sorted(E),kind='literal'));return True
        q=pair_drop(P)
        if q:
            h,slots,E=q;assert len(E)<313
            W.append(dict(route=via,new=len(E),scheme=sorted(E),kind='pair',axis=h,relation=slots));return True
        return False
    for i,D in enumerate(Q):
        if not L[i] and probe(D,[i]):break
    overlap=0
    if not W:
        for i,j in combinations(range(N),2):
            D,E=Q[i],Q[j]
            if D.keys().isdisjoint(E):continue
            overlap+=1
            if L[i]^L[j]^extQ(T,D,E):continue
            if probe(mergeD(D,E),[i,j]):break
    out=dict(sha=sha,rank=34743-N,nullity=N,proj_frozen=J,proj_active=K,pure_frozen=N-K,pure_active=N-J,mixed_quotient=J+K-N,support_hist=[[a,b,v]for (a,b),v in sorted(h.items())],linear_basis=all(not line(T,B)for B in Q),nonlinear_single_basis=sum(bool(t)for t in L),overlapping_pair_directions=overlap,reachable=dict(U),five_families=R,wins=W,pool=sorted(novel))
    print({k:v if k not in ('support_hist','five_families','wins','pool')else len(v)for k,v in out.items()},flush=True)
    opt.output.write_text(json.dumps(out,indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('output',type=Path);run(P.parse_args())
