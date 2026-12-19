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
def encode(W,prefix,relaxation,colors=None):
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
    for i in range(4):
        for u,g in rowK[i].items():
            ar=bit(20+i,2*i,2*i+1,u,False)
            for j in range(5):
                alpha=aa[i,j,u]
                for b in range(10):
                    br=conj(ar,vb(20+i,b));bd=conj(alpha,vb(4*j+i,b))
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
                    ac=conj(br,va(24+j,a));ad=conj(beta,va(4*j+i,a))
                    want=a//2==i and ((u>>(a%2))&1)
                    conditional_xor(g,ad,ac,want)
                    C.append([-g,beta,br])
                    C.append([-g,beta,va(24+j,a) if want else -va(24+j,a)])
    # Certified small twisted-swap obstructions, derived on color rectangles.
    # Any orthogonal rectangle is covered by output-unit zeros, max one
    # row-allocated zero per row and max one column-allocated zero per column.
    for u,w in itertools.product((1,2,3),repeat=2):
        k=(u&w).bit_count()%2
        for a,b in ([(3,4),(4,3)] if k else [(2,3),(3,2)]):
            for I in itertools.combinations(range(4),a):
                for J in itertools.combinations(range(5),b):
                    C.append([-rowK[i][u]for i in I]+[-colK[j][w]for j in J])
    for u in (1,2,3):
        opp=next(w for w in (1,2,3)if not ((u&w).bit_count()%2))
        C.append([-rowK[i][u]for i in range(4)])
        for I in itertools.combinations(range(4),3):
            C.append([-rowK[i][u]for i in I]+[colK[j][opp]for j in range(5)])
    for w in (1,2,3):
        opp=next(u for u in (1,2,3)if not ((u&w).bit_count()%2))
        for J in itertools.combinations(range(5),4):
            C.append([-colK[j][w]for j in J]+[rowK[i][opp]for i in range(4)])
    C.append([conj(rowK[i][u],colK[j][w])
              for i,j,u,w in itertools.product(range(4),range(5),(1,2,3),(1,2,3))
              if not ((u&w).bit_count()%2)])
    # Restrict output-test matrices to the 12-dimensional row/column parity kernel,
    # then project both other tensor legs onto the known confinement spaces.
    # This entire quotient is computed only by the 20 grid dyads and the three globals.
    C.append([rowK[0][1]]) # inner GL2 is transitive on the first row annihilator.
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
    Z={(k,u,v):new()for k,u,v in itertools.product(range(3),range(1,4),range(1,5))}
    for u,col in itertools.product(range(1,4),range(1,5)):
        cells={0,4*col,u,4*col+u}
        for i,j in itertools.product(range(4),range(5)):
            U=[D0[t,i,j]for t in sorted(cells)]+[conj(G[k,i,j],Z[k,u,col])for k in range(3)]
            if 4*j+i in cells:U.append(const[i,j])
            X.append([-U[0]]+U[1:])
    if colors is not None:
        row,col=colors
        C.extend([[rowK[i][z]]for i,z in enumerate(row)])
        C.extend([[colK[j][z]]for j,z in enumerate(col)])
    with Path(prefix+'.xcnf').open('w')as f:
        print('p cnf',v,len(C)+len(X),file=f)
        assert all(abs(z)<=v for q in C+X for z in q)
        for q in C:print(*q,0,file=f)
        for q in X:print('x'+str(q[0]),*q[1:],0,file=f)
    print('tight',dict(H),'A',dict(Counter(x.bit_count()for x in A0)),'B',dict(Counter(x.bit_count()for x in B0)),'CNF',v,len(C),len(X),flush=True)


def candidates():
    from collections import Counter
    # GL2 permutes the three nonzero row colors; physical permutations
    # sort rows and columns. Use sorted row multiplicities.
    for row in ((1,1,1,2),(1,1,2,2),(1,1,2,3)):
     for col in itertools.combinations_with_replacement((1,2,3),5):
      ort=lambda u,w:not ((u&w).bit_count()%2)
      if not any(ort(u,w)for u in row for w in col):continue
      R,C=Counter(row),Counter(col)
      if any(a*b>a+b for u,a in R.items()for w,b in C.items()if ort(u,w)):continue
      if any(a*b and ((a>=3 and b>=4)or(a>=4 and b>=3))for u,a in R.items()for w,b in C.items()if not ort(u,w)):continue
      if any(a>=3 and all(not ort(u,w)for w in col)for u,a in R.items()):continue
      if any(b>=4 and all(not ort(u,w)for u in row)for w,b in C.items()):continue
      if row==(1,1,2,3) and C[1]<C[3]:continue # remaining stabilizer swaps η=2,3 and ℓ=1,3
      yield row,col
if __name__=='__main__':
    P=Path('binary425-D208-new-W-strict-cap-candidate.json')
    W=json.loads(P.read_text())['W'];lim=int(sys.argv[1]);lo=int(sys.argv[2]);hi=int(sys.argv[3])
    S=list(candidates());print('COLOR CASES',len(S),flush=True)
    stats=Counter()
    for j,(row,col) in enumerate(S[lo:hi],lo):
        prefix=f'binary425-D223-colored-structured-W-quotient-{j:02}'
        encode(W,prefix,False,(row,col))
        f=Path(prefix+'.solver.log')
        with f.open('w')as g:
            z=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),prefix+'.xcnf'],stdout=g,stderr=g).returncode
        print(j,row,col,z,flush=True)
        stats[z]+=1
    print('done',dict(stats),flush=True)
