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
def encode(W,prefix,phase=None):
    A0,B0,H=rankfilters(W)
    r=len(W);assert r==32 and W[:20]==[1<<i for i in range(20)]
    def va(t,i):return 1+t*18+i
    def vb(t,j):return 1+t*18+8+j
    def vp(t,i,j):return 1+r*18+t*80+i*10+j
    v=r*(18+80);C=[];X=[]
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
        I=[w]+[q for q in range(20,32)if W[q]>>w&1]
        i,k=w%4,w//4
        for a,b in itertools.product(range(8),range(10)):
            U=[vp(t,a,b)for t in I]
            rhs=(a//2==i and b%5==k and a%2==b//5)
            if not rhs:U[0]=-U[0]
            X.append(U)
    # Exact inner GL2 symmetry: normalize first nonzero row of A_0 to color 01.
    # This never touches any W forms.
    for j in range(4):
        prev=[va(0,k)for k in range(2*j)]
        C.append(prev+[-va(0,2*j+1)])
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
        I=[t for t,w in enumerate(W)if all(((w>>(4*j))&15)&(15^(1<<i))==0 for j in range(5))]
        assert I==[4*j+i for j in range(5)]+[20+i]
        S={z:new()for z in (1,2,3)};one(list(S.values()))
        rowK[i]=S
        for z,g in S.items():
            for t in range(32):
                if t not in I:C.append([-g,-bit(t,2*i,2*i+1,z,False)])
            for j in range(5):aa[i,j,z]=bit(4*j+i,2*i,2*i+1,z,False)
            for j,k in itertools.combinations(range(5),2):C.append([-g,aa[i,j,z],aa[i,k,z]])
    for j in range(5):
        I=[t for t,w in enumerate(W)if w&(((1<<20)-1)^(15<<(4*j)))==0]
        assert I==[4*j+i for i in range(4)]+[24+j]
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
    with Path(prefix+'.xcnf').open('w')as f:
        print('p cnf',v,len(C)+len(X),file=f)
        for q in C:print(*q,0,file=f)
        for q in X:print('x'+str(q[0]),*q[1:],0,file=f)
    print('tight',dict(H),'A',dict(Counter(x.bit_count()for x in A0)),'B',dict(Counter(x.bit_count()for x in B0)),'CNF',v,len(C),len(X),flush=True)
    return va,vb
if __name__=='__main__':
    P=Path('binary425-D208-new-W-strict-cap-candidate.json')
    W=json.loads(P.read_text())['W'];prefix='binary425-D210-rank-slack-one-structured-W-sat';lim=int(sys.argv[1])
    va,vb=encode(W,prefix)
    f=Path(prefix+'.solver.log')
    with f.open('w')as g:
        z=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','1','--threads','1','--maxtime',str(lim),prefix+'.xcnf'],stdout=g,stderr=g).returncode
    print('solver status',z,flush=True)
    if z==10:
        M={int(x)for l in f.read_text().splitlines()if l.startswith('v ')for x in l[2:].split()if int(x)>0}
        T=[(sum((va(t,i)in M)<<i for i in range(8)),sum((vb(t,j)in M)<<j for j in range(10)),W[t])for t in range(32)]
        assert all(all(t)for t in T) and calc(T)==target
        Path('binary425-D210-RANK32-FRESH-OUTPUT-CODE-EXACT.json').write_text(json.dumps({'shape':[4,2,5],'terms':T},indent=2)+'\n')
        print('EXACT RANK 32',flush=True)
