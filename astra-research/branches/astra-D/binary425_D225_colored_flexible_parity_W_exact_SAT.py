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
def encode(W,prefix,colors):
    A0=[65535]*32;B0=[0xffffffff]*32;H={}
    r=len(W);assert r==32 and W[:20]==[1<<i for i in range(20)]
    def va(t,i):return 1+t*18+i
    def vb(t,j):return 1+t*18+8+j
    def vp(t,i,j):return 1+r*18+t*80+i*10+j
    def vw(t,w):return 1+r*(18+80)+(t-29)*20+w
    def vtrip(t,i,j,w):return 1+r*(18+80)+60+((t-29)*80+i*10+j)*20+w
    off=r*(18+80)+60+4800
    def rw(i,j):return off+1+5*i+j
    def cw(i,j):return off+21+4*j+i
    def vr(k,a,b,w):return off+41+((k*20+w)*8+a)*10+b
    v=off+40+3200;C=[];X=[]
    for i in range(4):
        for j in range(5):C.append([rw(i,k)for k in range(5)if k!=j])
    for j in range(5):
        for i in range(4):C.append([cw(k,j)for k in range(4)if k!=i])
    # Permute columns to put row 0's 1s first, then permute rows 1..3
    # to put the first column-cohort 1s first among them.
    for t in range(29,32):
        for i in range(4):C.append([vw(t,4*j+k)for j in range(5)for k in range(4)if k!=i])
        for j in range(5):C.append([vw(t,4*k+i)for i in range(4)for k in range(5)if k!=j])
        for a,b,w in itertools.product(range(8),range(10),range(20)):
            x,y,z=vp(t,a,b),vw(t,w),vtrip(t,a,b,w)
            C += [[-z,x],[-z,y],[-x,-y,z]]

    for t in range(r):
        C.append([va(t,i)for i in range(8)]);C.append([vb(t,j)for j in range(10)])
        for i in range(8):
            for j in range(10):
                a,b,p=va(t,i),vb(t,j),vp(t,i,j)
                C += [[-p,a],[-p,b],[-a,-b,p]]
        for k in basis(q for q in range(1,16)if all((q&x).bit_count()%2==0 for x in bits(A0[t]))):
            for j in range(2):
                U=[va(t,2*i+j)for i in bits(k)];X.append([-U[0]]+U[1:])
        for k in basis(q for q in range(1,32)if all((q&x).bit_count()%2==0 for x in bits(B0[t]))):
            for j in range(2):
                U=[vb(t,5*j+i)for i in bits(k)];X.append([-U[0]]+U[1:])
    for w in range(20):
        I=[w]
        i,k=w%4,w//4
        for a,b in itertools.product(range(8),range(10)):
            z0,z1=vr(0,a,b,w),vr(1,a,b,w)
            a0,a1=vp(20+i,a,b),vp(24+k,a,b)
            b0,b1=rw(i,k),cw(i,k)
            for x,y,z in [(a0,b0,z0),(a1,b1,z1)]:C.extend([[-z,x],[-z,y],[-x,-y,z]])
            U=[vp(t,a,b)for t in I]+[z0,z1]+[vtrip(t,a,b,w)for t in range(29,32)]
            rhs=(a//2==i and b%5==k and a%2==b//5)
            if not rhs:U[0]=-U[0]
            X.append(U)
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
            for t in range(32):
                if t not in I:C.append([-g,-bit(t,2*i,2*i+1,z,False)])
            for j in range(5):aa[i,j,z]=bit(4*j+i,2*i,2*i+1,z,False)
            for j,k in itertools.combinations(range(5),2):C.append([-g,aa[i,j,z],aa[i,k,z]])
    for j in range(5):
        I=[4*j+i for i in range(4)]+[24+j]
        S={z:new()for z in (1,2,3)};one(list(S.values()))
        colK[j]=S
        for z,g in S.items():
            for t in range(32):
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
                alpha=aa[i,j,u]; r0=conj(ar,rw(i,j))
                C.append([-g,alpha,rw(i,j)])
                for b in range(10):
                    br=conj(r0,vb(20+i,b));bd=conj(alpha,vb(4*j+i,b))
                    want=b%5==j and ((u>>(b//5))&1)
                    conditional_xor(g,bd,br,want)
                    # If the unit coefficient vanishes, this parity factor is forced.
                    C.append([-g,alpha,ar])
                    C.append([-g,alpha,vb(20+i,b) if want else -vb(20+i,b)])
    for j in range(5):
        for u,g in colK[j].items():
            br=bit(24+j,j,5+j,u,True)
            for i in range(4):
                beta=bb[i,j,u]; c0=conj(br,cw(i,j))
                C.append([-g,beta,cw(i,j)])
                for a in range(8):
                    ac=conj(c0,va(24+j,a));ad=conj(beta,va(4*j+i,a))
                    want=a//2==i and ((u>>(a%2))&1)
                    conditional_xor(g,ad,ac,want)
                    C.append([-g,beta,br])
                    C.append([-g,beta,va(24+j,a) if want else -va(24+j,a)])
    row,col=colors
    C.extend([[rowK[i][z]]for i,z in enumerate(row)])
    C.extend([[colK[j][z]]for j,z in enumerate(col)])
    with Path(prefix+'.xcnf').open('w')as f:
        print('p cnf',v,len(C)+len(X),file=f)
        for q in C:print(*q,0,file=f)
        for q in X:print('x'+str(q[0]),*q[1:],0,file=f)
    print('tight',dict(H),'A',dict(Counter(x.bit_count()for x in A0)),'B',dict(Counter(x.bit_count()for x in B0)),'CNF',v,len(C),len(X),flush=True)
    return va,vb,vw,rw,cw

def patterns():
    for row in ((1,1,1,1),(1,1,1,2),(1,1,2,2),(1,1,2,3)):
     for col in itertools.combinations_with_replacement((1,2,3),5):
      R,C=Counter(row),Counter(col)
      if any(a*b>a+b for u,a in R.items()for w,b in C.items()if not ((u&w).bit_count()%2)):continue
      if row in ((1,1,1,1),(1,1,2,3)) and C[1]<C[3]:continue
      if row==(1,1,2,2) and C[1]<C[2]:continue
      yield row,col
if __name__=='__main__':
    P=Path('binary425-D208-new-W-strict-cap-candidate.json')
    W=json.loads(P.read_text())['W'];lim=int(sys.argv[1]);lo=int(sys.argv[2]);hi=int(sys.argv[3])
    cases=list(patterns());print('COLOR CASES',len(cases),flush=True)
    stats=Counter()
    for j,(row,col) in enumerate(cases[lo:hi],lo):
        prefix=f'binary425-D225-colored-flexible-parity-W-exact-{j:02}'
        va,vb,vw,rw,cw=encode(W,prefix,(row,col))
        f=Path(prefix+'.solver.log')
        with f.open('w')as g:
            z=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),prefix+'.xcnf'],stdout=g,stderr=g).returncode
        print(j,row,col,z,flush=True);stats[z]+=1
        if z==10:
            M={int(x)for l in f.read_text().splitlines()if l.startswith('v ')for x in l[2:].split()if int(x)>0}
            V=W[:20]+[sum((rw(i,j)in M)<<(4*j+i)for j in range(5))for i in range(4)]+[sum((cw(i,j)in M)<<(4*j+i)for i in range(4))for j in range(5)]+[sum((vw(t,w)in M)<<w for w in range(20))for t in range(29,32)]
            T=[(sum((va(t,i)in M)<<i for i in range(8)),sum((vb(t,j)in M)<<j for j in range(10)),V[t])for t in range(32)]
            assert all(all(t)for t in T) and calc(T)==target
            Path('binary425-D225-RANK32-FLEXIBLE-PARITY-COLORS-EXACT.json').write_text(json.dumps({'shape':[4,2,5],'terms':T,'color_case':j},indent=2)+'\n')
            print('EXACT RANK 32',j,flush=True);break
    print('done',dict(stats),flush=True)
