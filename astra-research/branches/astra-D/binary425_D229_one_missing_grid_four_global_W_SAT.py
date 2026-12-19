"""Fresh rank-32 W templates: nineteen grid rays, nine full parities, four globals."""
from binary425_D109_single_axis_tangent import *
from pathlib import Path
import itertools,subprocess,json,sys
from collections import Counter

def cases():
    for A in [(1,1,1),(1,1,2),(1,2,3)]:
     for B in itertools.combinations_with_replacement((1,2,3),4):
        R,C=Counter(A),Counter(B)
        if any(a*b>a+b for u,a in R.items()for w,b in C.items()if not ((u&w).bit_count()%2)):continue
        if A in ((1,1,1),(1,2,3)) and C[1]<C[3]:continue # residual inner swap tie
        yield A,B
def encode(prefix,Acolors,Bcolors):
    def va(t,i):return 1+t*18+i
    def vb(t,j):return 1+t*18+8+j
    def vp(t,a,b):return 1+32*18+t*80+a*10+b
    v=32*(18+80)
    vw={(t,w):v+1+(t-28)*20+w for t in range(28,32)for w in range(20)};v+=80
    vt={(t,a,b,w):v+1+(((t-28)*8+a)*10+b)*20+w for t in range(28,32)for a in range(8)for b in range(10)for w in range(20)};v+=6400
    C=[];X=[]
    def new():
        nonlocal v
        v+=1;return v
    def conj(x,y):
        z=new();C.extend([[-z,x],[-z,y],[-x,-y,z]])
        return z
    def cond_xor(g,a,b,r):
        if r:C.extend([[-g,a,b],[-g,-a,-b]])
        else:C.extend([[-g,-a,b],[-g,a,-b]])
    def bit(t,p,q,x,newb):
        u=(vb if newb else va)
        if x==1:return u(t,p)
        if x==2:return u(t,q)
        j=new();X.append([-j,u(t,p),u(t,q)]);return j
    for t in range(32):
        C.append([va(t,i)for i in range(8)]);C.append([vb(t,j)for j in range(10)])
        for a,b in itertools.product(range(8),range(10)):
            x,y,z=va(t,a),vb(t,b),vp(t,a,b)
            C += [[-z,x],[-z,y],[-x,-y,z]]
    for t in range(28,32):
        for i in range(3):C.append([vw[t,4*j+k]for j in range(5)for k in range(4)if k!=i])
        for j in range(4):C.append([vw[t,4*k+i]for i in range(4)for k in range(5)if k!=j])
        for a,b,w in itertools.product(range(8),range(10),range(20)):
            x,y,z=vp(t,a,b),vw[t,w],vt[t,a,b,w]
            C.extend([[-z,x],[-z,y],[-x,-y,z]])
    for w in range(20):
        i,k=w%4,w//4
        for a,b in itertools.product(range(8),range(10)):
            U=[vp(19+i,a,b),vp(23+k,a,b)]+[vt[t,a,b,w]for t in range(28,32)]
            if w<19:U.append(vp(w,a,b))
            want=a//2==i and b%5==k and a%2==b//5
            X.append([U[0] if want else -U[0]]+U[1:])
    # All unaffected row and column complement cuts have exactly slack one.
    aa={};bb={}
    for i,u in enumerate(Acolors):
        I=[4*j+i for j in range(5)]+[19+i]
        for t in range(32):
            if t not in I:C.append([-bit(t,2*i,2*i+1,u,False)])
        for j in range(5):aa[i,j]=bit(4*j+i,2*i,2*i+1,u,False)
        for j,k in itertools.combinations(range(5),2):C.append([aa[i,j],aa[i,k]])
        ar=bit(19+i,2*i,2*i+1,u,False)
        g=new();C.append([g])
        for j in range(5):
            alpha=aa[i,j]
            C.append([alpha,ar])
            for b in range(10):
                br=conj(ar,vb(19+i,b));bd=conj(alpha,vb(4*j+i,b))
                want=b%5==j and ((u>>(b//5))&1)
                cond_xor(g,bd,br,want)
                C.append([alpha,vb(19+i,b) if want else -vb(19+i,b)])
    for j,u in enumerate(Bcolors):
        I=[4*j+i for i in range(4)]+[23+j]
        for t in range(32):
            if t not in I:C.append([-bit(t,j,5+j,u,True)])
        for i in range(4):bb[i,j]=bit(4*j+i,j,5+j,u,True)
        for i,k in itertools.combinations(range(4),2):C.append([bb[i,j],bb[k,j]])
        br=bit(23+j,j,5+j,u,True)
        g=new();C.append([g])
        for i in range(4):
            beta=bb[i,j];C.append([beta,br])
            for a in range(8):
                ac=conj(br,va(23+j,a));ad=conj(beta,va(4*j+i,a))
                want=a//2==i and ((u>>(a%2))&1)
                cond_xor(g,ac,ad,want)
                C.append([beta,va(23+j,a) if want else -va(23+j,a)])
    for i,j in itertools.product(range(3),range(4)):
        u,w=Acolors[i],Bcolors[j]
        if (u&w).bit_count()%2:C.extend([[aa[i,j]],[bb[i,j]]])
        else:C.append([-aa[i,j],-bb[i,j]])
    with Path(prefix+'.xcnf').open('w')as f:
        print('p cnf',v,len(C)+len(X),file=f)
        for q in C:print(*q,0,file=f)
        for q in X:print('x'+str(q[0]),*q[1:],0,file=f)
    return va,vb,vw
if __name__=='__main__':
    lo,hi,lim=map(int,sys.argv[1:4]);P=list(cases());stats=Counter()
    print('color cases',len(P),flush=True)
    for k,(A,B)in enumerate(P[lo:hi],lo):
        prefix=f'binary425-D229-one-hole-four-globals-{k:02}'
        va,vb,vw=encode(prefix,A,B)
        f=Path(prefix+'.solver.log')
        with f.open('w')as g:
            z=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),prefix+'.xcnf'],stdout=g,stderr=g).returncode
        print(k,A,B,z,flush=True);stats[z]+=1
        if z==10:
            M={int(x)for l in f.read_text().splitlines()if l.startswith('v ')for x in l[2:].split()if int(x)>0}
            W=[1<<i for i in range(19)]+[sum(1<<(4*j+i)for j in range(5))for i in range(4)]+[15<<(4*j) for j in range(5)]+[sum((vw[t,w]in M)<<w for w in range(20))for t in range(28,32)]
            T=[(sum((va(t,i)in M)<<i for i in range(8)),sum((vb(t,j)in M)<<j for j in range(10)),W[t])for t in range(32)]
            assert all(all(t)for t in T) and calc(T)==target
            Path('binary425-D229-RANK32-ONE-HOLE-OUTPUT-EXACT.json').write_text(json.dumps({'shape':[4,2,5],'terms':T,'case':k},indent=2)+'\n')
            print('EXACT RANK 32',k,flush=True);break
    print('done',dict(stats),flush=True)
