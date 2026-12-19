"""Finite binary16: witnesses with a normal correctly rounded target."""
from pathlib import Path
import random, gzip, json, sys
P=Path(__file__).resolve().parent

def unpack(n):return json.loads(gzip.decompress((P/n).read_bytes()))

def binary16(z,implicit):
    if not z:return 0
    sg=1 if z>0 else -1
    z=abs(z)
    if z*2**14<2**implicit or z>65504*2**implicit:raise OverflowError
    step=1<<max(0,z.bit_length()-11)
    q,r=divmod(z,step)
    val=(q+(2*r>step or 2*r==step and q%2))*step
    if val>65504*2**implicit:raise OverflowError
    return sg*val

def run(stage,x,implicit):
    n,G,O=stage; v=[0]+x
    def fetch(i):return v[i] if i>=0 else -v[-i]
    for a,b in G:v.append(binary16(fetch(a)+fetch(b),implicit))
    return [fetch(i)for i in O]

def evaluate(prog,shape,g,A,B,j):
    m,n,p=shape;k,i=divmod(g,m)
    assert A[i*n+j]==0 and B[j*p+k]==0
    assert all(not A[i*n+h] and not B[h*p+k] for h in range(n))
    au=[4096*x+(a==i*n+j) for a,x in enumerate(A)]
    bu=[4096*x+(b==j*p+k) for b,x in enumerate(B)]
    l=run(prog[0],au,7);r=run(prog[1],bu,7)
    Z=[binary16(x*y,14) for x,y in zip(l,r)]
    out=run(prog[2],Z,14)
    assert sum(au[i*n+h]*bu[h*p+k] for h in range(n))==1
    return out[g]

def choose(prog,shape,g,rand):
    m,n,p=shape;k,i=divmod(g,m)
    if m==n==p==2 and k==i:
        i2=1-i
        A=[int(s==i2*2+i2) for s in range(4)]
        B=A[:]; j=i
        f=evaluate(prog,shape,g,A,B,j)
        if f==0:return A,B,j,f
    aa=[x for x in range(m*n) if x//n!=i]
    bb=[x for x in range(n*p) if x%p!=k]
    for tries in range(3000):
        A=[0]*(m*n);B=[0]*(n*p)
        d=1+(tries//45)%min(15,len(aa),len(bb))
        for h in rand.sample(aa,d):A[h]=rand.choice((-1,1))
        for h in rand.sample(bb,d):B[h]=rand.choice((-1,1))
        j=rand.randrange(n)
        try:f=evaluate(prog,shape,g,A,B,j)
        except OverflowError:continue
        if f==0:return A,B,j,f
    return None

def main():
    H=P/'half.json.gz'
    ans=unpack(H.name) if '--verify' in sys.argv else {}
    for nam,(sh,prog) in unpack('circuits.json.gz').items():
        rr=random.Random(2774165263)
        if nam not in ans:
            ans[nam]=[choose(prog,sh,g,rr) for g in range(sh[0]*sh[2])]
        F=ans[nam]
        for g,z in enumerate(F):
            if z:
                a,b,j,f=z
                assert evaluate(prog,sh,g,a,b,j)==f==0
                m,n,p=sh; k,i=divmod(g,m)
                # Independent per-row/column normalization by powers of two:
                # all other nonzero input entries have magnitude 32, while
                # each target side's lone nonzero entry has magnitude 2^-7.
                aa=[x or int(h==i*n+j) for h,x in enumerate(a)]
                bb=[x or int(h==j*p+k) for h,x in enumerate(b)]
                l=run(prog[0],aa,0);r=run(prog[1],bb,0)
                c=run(prog[2],[binary16(x*y,0) for x,y in zip(l,r)],0)
                # Restoring the product of those target scales maps 1 to 2^-14.
                assert c[g]==1
        print(nam, 'normal-target zeros without scaling; all repaired with scaling:',
              sum(v is not None for v in F),'/',len(F),flush=True)
    if '--verify' not in sys.argv:H.write_bytes(gzip.compress(json.dumps(ans,separators=(',',':')).encode(),mtime=0))

if __name__=='__main__':main()
