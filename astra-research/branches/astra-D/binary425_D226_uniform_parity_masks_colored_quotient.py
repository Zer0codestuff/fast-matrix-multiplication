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
    A0=[65535]*32;B0=[0xffffffff]*32;H={}
    r=len(W);assert r==32 and W[:20]==[1<<i for i in range(20)]
    def va(t,i):return 1+t*18+i
    def vb(t,j):return 1+t*18+8+j
    assert r==32
    v=18*29;C=[];X=[]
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
                    br=conj(ar,vb(20+i,b)) if (rw>>j)&1 else zero;bd=conj(alpha,vb(4*j+i,b))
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
                    ac=conj(br,va(24+j,a)) if (cw>>i)&1 else zero;ad=conj(beta,va(4*j+i,a))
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
    for t in range(20):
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
          for t,i,j in itertools.product(range(20),range(4),range(5))}
    if relaxation:
        G={(k,i,j):new() for k,i,j in itertools.product(range(3),range(4),range(5))}
    else:
        GA={(k,i):new() for k,i in itertools.product(range(3),range(4))}
        GB={(k,j):new() for k,j in itertools.product(range(3),range(5))}
        G={(k,i,j):conj(GA[k,i],GB[k,j]) for k,i,j in itertools.product(range(3),range(4),range(5))}
    UB=basis(x for x in range(1,16)if not ((x&cw).bit_count()%2))
    VB=basis(x for x in range(1,32)if not ((x&rw).bit_count()%2))
    assert len(UB)==3 and len(VB)==4
    Z={(k,u,v):new()for k,u,v in itertools.product(range(3),UB,VB)}
    for u,col in itertools.product(UB,VB):
        cells={4*j+i for i in bits(u)for j in bits(col)}
        for i,j in itertools.product(range(4),range(5)):
            U=[D0[t,i,j]for t in sorted(cells)]+[conj(G[k,i,j],Z[k,u,col])for k in range(3)]
            if 4*j+i in cells:U.append(const[i,j])
            X.append([-U[0]]+U[1:])
    with Path(prefix+'.xcnf').open('w')as f:
        print('p cnf',v,len(C)+len(X),file=f)
        assert all(abs(z)<=v for q in C+X for z in q)
        for q in C:print(*q,0,file=f)
        for q in X:print('x'+str(q[0]),*q[1:],0,file=f)
    print('tight',dict(H),'A',dict(Counter(x.bit_count()for x in A0)),'B',dict(Counter(x.bit_count()for x in B0)),'CNF',v,len(C),len(X),flush=True)


def action(row,col,a,b,rw,cw):
    L=[0,a,b,a^b]
    I=[next(y for y in range(4)if all(((L[x]&y).bit_count()%2)==((x&z).bit_count()%2)for x in range(4)))for z in range(4)]
    def ordered(seq,mask):
        Q=[iter(sorted(seq[i]for i in range(len(seq))if (mask>>i)&1==z))for z in (0,1)]
        return tuple(next(Q[(mask>>i)&1])for i in range(len(seq)))
    return ordered([L[u]for u in row],cw),ordered([I[w]for w in col],rw)
def valid(row,col,rw,cw):
    countsR,countsC=Counter(row),Counter(col)
    if any(a*b>a+b for u,a in countsR.items()for w,b in countsC.items()if not ((u&w).bit_count()%2)):return False
    for m in range(2,5):
     for n in range(2,6):
      for I in itertools.combinations(range(4),m):
       for J in itertools.combinations(range(5),n):
        U={row[i]for i in I};V={col[j]for j in J}
        if not all((u&w).bit_count()%2 for u in U for w in V):continue
        assert min(len(U),len(V))==1 and max(len(U),len(V))<=2
        tr=sum(cw>>i&1 for i in I);tc=sum(rw>>j&1 for j in J)
        a=m-int(bool(tr))-int(len(U)>1)
        b=n-int(bool(tc))-int(len(V)>1)
        d=min(a,b,max(0,tr-1),max(0,tc-1));gap=a*b-d*(d+1)//2
        if gap>3:return False
        if gap==3 and tuple(sorted((a,b))) in ((2,3),(3,3)):return False
    return True
def patterns(rw,cw):
    S=set()
    for r in itertools.product((1,2,3),repeat=4):
      for c in itertools.product((1,2,3),repeat=5):
        h=min(action(r,c,a,b,rw,cw)for a,b in itertools.permutations((1,2,3),2))
        S.add(h)
    return [h for h in sorted(S) if valid(*h,rw,cw)]
if __name__=='__main__':
    P=Path('binary425-D208-new-W-strict-cap-candidate.json')
    W=json.loads(P.read_text())['W'];lim=int(sys.argv[1]);lo=int(sys.argv[2]);hi=int(sys.argv[3])
    rw=(1<<int(sys.argv[4]))-1;cw=(1<<int(sys.argv[5]))-1
    cases=patterns(rw,cw);print('COLOR CASES',len(cases),'masks',rw,cw,flush=True)
    stats=Counter()
    for j,(row,col) in enumerate(cases[lo:hi],lo):
        prefix=f'binary425-D226-uniform-parity-mask-{rw}-{cw}-colored-quotient-{j:03}'
        encode(W,prefix,False,rw,cw,(row,col))
        f=Path(prefix+'.solver.log')
        with f.open('w')as g:
            z=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),prefix+'.xcnf'],stdout=g,stderr=g).returncode
        print(j,row,col,z,flush=True);stats[z]+=1
    print('done',dict(stats),flush=True)
