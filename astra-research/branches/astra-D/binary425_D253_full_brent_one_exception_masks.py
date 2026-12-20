"""Exact fixed-W matrix multiplication SAT, using a fresh rank-weight/physical code."""
from binary425_D109_single_axis_tangent import *
from pathlib import Path
from collections import Counter
import itertools, subprocess, json,sys

def subspaces(d):
    S=[(1,())];seen={1}
    for V,C in S:
        for i in range(1,1<<d):
            if V>>i&1:continue
            u=V|sum(1<<(i^j) for j in bits(V))
            if u not in seen:seen.add(u);S.append((u,C+(i,)))
    return S[1:]
def line(u,v):return sum(u<<(j*4)for j in bits(v))
def lb(a,b):
    if not a or not b:return 0
    if a>b:a,b=b,a
    return (2*b if a==1 else (7*b+1)//2 if a==2 else (24*b+6)//5 if a==3 else 26 if b==4 else 32)
def rankfilters(W):
    A=[(1<<16)-1]*len(W);B=[(1<<32)-1]*len(W)
    hist=Counter();X={}
    for M,U in subspaces(4):
        for N,V in subspaces(5):
            n,m=len(U),len(V)
            if (n,m)==(4,5):continue
            Q=[line(u,v)for u in U for v in V]
            act=[i for i,w in enumerate(W)if any((w&q).bit_count()%2 for q in Q)]
            z=lb(n,m);need=z+int(z+max(lb(4-n,5),lb(4,5-m))>32)
            assert len(act)>=need, (U,V,len(act),need)
            if len(act)==z:
                hist[n,m]+=1
                for i in act:A[i]&=M;B[i]&=N
    assert all(x>1 for x in A+B)
    return A,B,hist
def basis(labels):
    K={}
    for w in labels:
        z=w
        while z:
            p=z.bit_length()-1
            if p in K:z^=K[p]
            else:K[p]=z;break
    return list(K.values())
def encode(W,prefix,relaxation,rw,cw,colors):
    assert len(rw)==4 and len(cw)==5
    A0=[65535]*32;B0=[0xffffffff]*32;H={}
    r=len(W);assert r==32 and W[:20]==[1<<i for i in range(20)]
    def va(t,i):return 1+t*18+i
    def vb(t,j):return 1+t*18+8+j
    assert r==32
    v=18*32;C=[];X=[]
    for t in range(29):
        C.append([va(t,i)for i in range(8)]);C.append([vb(t,j)for j in range(10)])
    # Rank-defect confinement. A cut with n live products and rank lower L
    # allows at most n-L independent coefficient directions off its true support.
    # All nine standard cohorts of this specific W have slack exactly one.
    rowK={};colK={};aa={};bb={}
    def new():
        nonlocal v
        v+=1;return v
    def one(S):
        C.append(S);C.extend([[-x,-y]for x,y in itertools.combinations(S,2)])
    def bit(t,p,q,x,newb):
        u=(vb if newb else va)
        if x==1:return u(t,p)
        if x==2:return u(t,q)
        j=new();X.append([-j,u(t,p),u(t,q)]);return j
    for i in range(4):
        I=[4*j+i for j in range(5)]+[20+i]
        S={z:new()for z in (1,2,3)};one(list(S.values()))
        rowK[i]=S
        for z,g in S.items():
            for t in range(29):
                if t not in I:C.append([-g,-bit(t,2*i,2*i+1,z,False)])
            for j in range(5):aa[i,j,z]=bit(4*j+i,2*i,2*i+1,z,False)
            for j,k in itertools.combinations(range(5),2):C.append([-g,aa[i,j,z],aa[i,k,z]])
    for j in range(5):
        I=[4*j+i for i in range(4)]+[24+j]
        S={z:new()for z in (1,2,3)};one(list(S.values()))
        colK[j]=S
        for z,g in S.items():
            for t in range(29):
                if t not in I:C.append([-g,-bit(t,j,5+j,z,True)])
            for i in range(4):bb[i,j,z]=bit(4*j+i,j,5+j,z,True)
            for i,k in itertools.combinations(range(4),2):C.append([-g,bb[i,j,z],bb[k,j,z]])
    for i,j,u,w in itertools.product(range(4),range(5),(1,2,3),(1,2,3)):
        R=[-rowK[i][u],-colK[j][w]]
        if (u&w).bit_count()%2:C.extend([R+[aa[i,j,u]],R+[bb[i,j,w]]])
        else:C.append(R+[-aa[i,j,u],-bb[i,j,w]])
    # Redundant exact one-input slice identities specialized to the known W pencil.
    # These hold independently of the three global output forms.
    def conj(x,y):
        z=new();C.extend([[-z,x],[-z,y],[-x,-y,z]])
        return z
    def conditional_xor(g,a,b,r):
        if r:C.extend([[-g,a,b],[-g,-a,-b]])
        else:C.extend([[-g,-a,b],[-g,a,-b]])
    zero=new();C.append([-zero])
    for i in range(4):
        for u,g in rowK[i].items():
            ar=bit(20+i,2*i,2*i+1,u,False)
            for j in range(5):
                alpha=aa[i,j,u]
                for b in range(10):
                    br=conj(ar,vb(20+i,b)) if (rw[i]>>j)&1 else zero;bd=conj(alpha,vb(4*j+i,b))
                    want=b%5==j and ((u>>(b//5))&1)
                    conditional_xor(g,bd,br,want)
                    # If the unit coefficient vanishes, this parity factor is forced.
                    C.append([-g,alpha,ar])
                    C.append([-g,alpha,vb(20+i,b) if want else -vb(20+i,b)])
    for j in range(5):
        for u,g in colK[j].items():
            br=bit(24+j,j,5+j,u,True)
            for i in range(4):
                beta=bb[i,j,u]
                for a in range(8):
                    ac=conj(br,va(24+j,a)) if (cw[j]>>i)&1 else zero;ad=conj(beta,va(4*j+i,a))
                    want=a//2==i and ((u>>(a%2))&1)
                    conditional_xor(g,ad,ac,want)
                    C.append([-g,beta,br])
                    C.append([-g,beta,va(24+j,a) if want else -va(24+j,a)])
    # Restrict output-test matrices to the 12-dimensional row/column parity kernel,
    # then project both other tensor legs onto the known confinement spaces.
    # This entire quotient is computed only by the 20 grid dyads and the three globals.
    row,col=colors
    C.extend([[rowK[i][z]]for i,z in enumerate(row)])
    C.extend([[colK[j][z]]for j,z in enumerate(col)])
    sel={1:2,2:1,3:1}
    A={};B={}
    for t in range(29):
        for i in range(4):
            q=new();A[t,i]=q
            for u,g in rowK[i].items():
                a=bit(t,2*i,2*i+1,sel[u],False)
                C += [[-g,-q,a],[-g,q,-a]]
        for j in range(5):
            q=new();B[t,j]=q
            for u,g in colK[j].items():
                b=bit(t,j,5+j,sel[u],True)
                C += [[-g,-q,b],[-g,q,-b]]
    const={}
    for i,j in itertools.product(range(4),range(5)):
        q=new();const[i,j]=q
        for u,w in itertools.product((1,2,3),repeat=2):
            p=(sel[u]&sel[w]).bit_count()%2
            C.append([-rowK[i][u],-colK[j][w],q if p else -q])
    D0={(t,i,j):conj(A[t,i],B[t,j])
          for t,i,j in itertools.product(range(29),range(4),range(5))}
    if relaxation:
        G={(k,i,j):new() for k,i,j in itertools.product(range(3),range(4),range(5))}
    else:
        GA={(k,i):new() for k,i in itertools.product(range(3),range(4))}
        GB={(k,j):new() for k,j in itertools.product(range(3),range(5))}
        G={(k,i,j):conj(GA[k,i],GB[k,j]) for k,i,j in itertools.product(range(3),range(4),range(5))}
    W0=[sum(1<<(4*j+i)for j in bits(rw[i]))for i in range(4)]
    W0 += [cw[j]<<(4*j) for j in range(5)]
    Z={(k,u):new()for k,u in itertools.product(range(3),range(20))}
    H=range(20)
    for k in range(3):
        for i in range(4):C.append([Z[k,u]for u in H if u%4!=i])
        for j in range(5):C.append([Z[k,u]for u in H if u//4!=j])
    for u in H:
        i0,j0=u%4,u//4
        for i,j in itertools.product(range(4),range(5)):
            U=[D0[u,i,j]]+[D0[20+t,i,j]for t,w in enumerate(W0)if w>>u&1]+[conj(G[k,i,j],Z[k,u])for k in range(3)]
            if (i,j)==(i0,j0):U.append(const[i,j])
            X.append([-U[0]]+U[1:])
    # Full Brent refinement for the groups in which the projected model
    # did not determine all coefficients. Last-three raw A/B are fixed by
    # the 1D confinement coordinates once their color projections are known.
    for t in range(29,32):
        C.append([va(t,i)for i in range(8)])
        C.append([vb(t,j)for j in range(10)])
        k=t-29
        for i,u in enumerate(row):
            a=bit(t,2*i,2*i+1,u,False);C.append([-a])
            b=bit(t,2*i,2*i+1,sel[u],False);C.extend([[-b,GA[k,i]],[-GA[k,i],b]])
        for j,u in enumerate(col):
            a=bit(t,j,5+j,u,True);C.append([-a])
            b=bit(t,j,5+j,sel[u],True);C.extend([[-b,GB[k,j]],[-GB[k,j],b]])
    raw={(t,a,b):conj(va(t,a),vb(t,b))for t,a,b in itertools.product(range(32),range(8),range(10))}
    for u,a,b in itertools.product(range(20),range(8),range(10)):
        i,j=u%4,u//4
        U=[raw[u,a,b]]+[raw[20+t,a,b]for t,w in enumerate(W0)if w>>u&1]
        U+=[conj(raw[29+k,a,b],Z[k,u])for k in range(3)]
        if not (a//2==i and b%5==j and a%2==b//5):U[0]=-U[0]
        X.append(U)
    with Path(prefix+'.xcnf').open('w')as f:
        print('p cnf',v,len(C)+len(X),file=f)
        assert all(abs(z)<=v for q in C+X for z in q)
        for q in C:print(*q,0,file=f)
        for q in X:print('x'+str(q[0]),*q[1:],0,file=f)
    print('test_dimension',len(H),'A',dict(Counter(x.bit_count()for x in A0)),'B',dict(Counter(x.bit_count()for x in B0)),'CNF',v,len(C),len(X),flush=True)


def bitpar(i):return i.bit_count()%2

def make_masks(a,b,x,y,s):
    R=[a]*4;C=[b]*5
    R[0]=x;C[0]=y
    return R,C

def candidates(R,C):
    def perm(R,C,p,q):
        return ([sum(((R[i]>>j)&1)<<y for y,j in enumerate(q))for i in p],
                 [sum(((C[j]>>i)&1)<<x for x,i in enumerate(p))for j in q])
    perms=[]
    for p,q in itertools.product(itertools.permutations(range(4)),itertools.permutations(range(5))):
        if perm(R,C,p,q)==(R,C):perms.append((p,q))
    def one(I, K):
        return all(not bitpar(u&v)for u in I for v in K)
    def valid(A,B):
        for u,v in itertools.product(range(1,4),repeat=2):
            x=A.count(u);y=B.count(v)
            if not bitpar(u&v)and x*y>x+y:return False
        for m,n in itertools.product(range(2,5),range(2,6)):
            for I,J in itertools.product(itertools.combinations(range(4),m),itertools.combinations(range(5),n)):
                AA={A[i]for i in I};BB={B[j]for j in J}
                if not all(bitpar(u&v)for u in AA for v in BB):continue
                ar=sum(1<<j for j in J);bc=sum(1<<i for i in I)
                V={R[i]&ar for i in I};U={C[j]&bc for j in J}
                if len(U)!=1 or len(V)!=1:continue
                v=next(iter(V));u=next(iter(U));a=m-int(bool(u))-(len(AA)-1);b=n-int(bool(v))-(len(BB)-1)
                k=min(a,b,max(0,u.bit_count()-1),max(0,v.bit_count()-1))
                gap=a*b-k*(k+1)//2
                if gap>3 or gap==3 and sorted((a,b)) in ([2,3],[3,3]):return False
        return True
    GL=[]
    for s,t in itertools.permutations((1,2,3),2):
        L=[0,s,t,s^t]
        N=[0]+[next(w for w in range(1,4)if all(bitpar(L[u]&w)==bitpar(u&v)for u in range(1,4)))for v in range(1,4)]
        GL.append((L,N))
    seen=set()
    for A,B in itertools.product(itertools.product((1,2,3),repeat=4),itertools.product((1,2,3),repeat=5)):
        if (A,B)in seen:continue
        for (p,q),(L,N) in itertools.product(perms,GL):
            seen.add((tuple(L[A[i]]for i in p),tuple(N[B[j]]for j in q)))
        if valid(A,B):yield A,B

if __name__=='__main__':
    W=json.loads(Path('binary425-D208-new-W-strict-cap-candidate.json').read_text())['W']
    x,rw,y,cw,lim,lo,hi=map(int,sys.argv[1:]);R=[x]+[rw]*3;C=[y]+[cw]*4
    assert min(q.bit_count()for q in R+C)>=2
    P=list(candidates(R,C));print('COLOR CASES',len(P),'R,C',R,C,flush=True)
    stats=Counter()
    for i,(A,B)in enumerate(P[lo:hi],lo):
        q=f'binary425-D253-full-brent-R{x}-{rw}-C{y}-{cw}-{i:03}'
        encode(W,q,False,R,C,(A,B))
        with Path(q+'.solver.log').open('w')as f:
            s=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),q+'.xcnf'],stdout=f,stderr=f).returncode
        print(i,A,B,s,flush=True);stats[s]+=1
    print('done',dict(stats),flush=True)
