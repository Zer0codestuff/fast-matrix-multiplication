"""Independent projective-bucket replay for two arbitrary bad bilinear multiplications."""
from verify import D,states,W,sign_normal
import json,itertools,math,random,sys
from collections import Counter
p=2147483647
assert all(p%d for d in range(2,math.isqrt(p)+1))
H=json.loads((D/'two-fault.json').read_text())['checks'];assert len(H)==4
n=len(states);I=[tuple(int(i==j) for j in range(4)) for i in range(4)]
C=[tuple(sum(a[z%7]*b[z//7]*w for z,w in enumerate(v)) for a,b in H) for v in states]+I
raw=[tuple(v)+(0,)*4 for v in states]+[(0,)*63+e for e in I]
N=len(raw);M=[[v%p for v in c] for c in C];pairs=list(itertools.combinations(range(4),2))
# Clean detection still holds when two failures are possible, even if one of
# the first two checksum groups is itself faulty. Later groups do not yet exist.
for u,v in itertools.combinations(C[:n+2],2):
    assert (u[0]*v[1]-u[1]*v[0])%p
def actual_rank(ids):
    basis=[];prime=257
    for i in ids:
        v=list(raw[i])
        for k,r in basis:
            c=v[k]%prime
            if c:v=[(a-c*b)%prime for a,b in zip(v,r)]
        j=next((k for k,x in enumerate(v) if x%prime),None)
        if j is not None:
            c=pow(v[j],-1,prime);basis.append((j,[c*x%prime for x in v]))
    return len(basis)
def replay():
    dep=Counter(); all_count=0; inversions=0
    for i in range(N-3):
        a=M[i]
        for j in range(i+1,N-2):
            b=M[j];r,s=next((r,s) for r,s in pairs if (a[r]*b[s]-a[s]*b[r])%p)
            t,u=[h for h in range(4) if h not in (r,s)];d=(a[r]*b[s]-a[s]*b[r])%p
            x0=(a[t]*b[s]-b[t]*a[s])%p;y0=(b[t]*a[r]-a[t]*b[r])%p
            x1=(a[u]*b[s]-b[u]*a[s])%p;y1=(b[u]*a[r]-a[u]*b[r])%p
            lines={};zeros=[];hist={}
            for k in range(j+1,N):
                v=M[k];x=(d*v[t]-x0*v[r]-y0*v[s])%p;y=(d*v[u]-x1*v[r]-y1*v[s])%p
                if x:
                    label=y*pow(x,-1,p)%p;inversions+=1
                elif y:label=-1
                else:zeros.append(k);continue
                lines.setdefault(label,[]).append(k)
            all_count+=math.comb(N-j-1,2)
            for k,l in itertools.combinations(zeros,2):
                assert actual_rank([i,j,k,l])==2;dep[2]+=1
            for values in lines.values():
                for k,l in itertools.chain(itertools.product(zeros,values),itertools.combinations(values,2)):
                    assert actual_rank([i,j,k,l])==3;dep[3]+=1
    assert all_count==math.comb(N,4)
    return dict(subsets=all_count,rank_deficient=dict(dep),quotient_inversions=inversions)
def decode(s):
    if not any(s):return [0]*63
    for i in range(N):
        a=M[i]
        for j in range(i+1,N):
            b=M[j];r,z=next((x,y) for x,y in pairs if (a[x]*b[y]-b[x]*a[y])%p)
            det=(a[r]*b[z]-b[r]*a[z])%p;u=(s[r]*b[z]-s[z]*b[r])%p;v=(s[z]*a[r]-s[r]*a[z])%p
            if all((det*c-u*x-v*y)%p==0 for c,x,y in zip(s,a,b)):
                inv=pow(det,-1,p);return [((u*x+v*y)*inv)%p for x,y in zip(raw[i][:63],raw[j][:63])]
    raise AssertionError('no two-error explanation')
def simulate():
    rr=random.Random(9385);tests=[[],[(0,1)],[(0,1),(24,-7)],[(313,1),(328,-3)],[(313,1),(320,9)],[(320,1),(335,-2)],[(330,1),(334,1)],[(0,5),(327,-3)],[(310,3),(337,9)],[(313,9),(314,-9)]]
    tests.extend([[(rr.randrange(341),rr.randint(1,100)),(rr.randrange(341),rr.randint(-100,-1))] for _ in range(32)])
    dups=next(g for w in states if len(g:=[j for j,t in enumerate(W) if sign_normal(t)==w])>1)
    i,j=dups[:2];tests.append([(i,next(x for x in W[i] if x)),(j,-next(x for x in W[j] if x))])
    zero=0
    for f in tests:
        c=[0]*63;s=[0]*4
        for pos,e in f:
            if pos<313:
                for k,w in enumerate(W[pos]):c[k]=(c[k]+e*w)%p
        for k,(a,b) in enumerate(H):s[k]=sum(a[z%7]*b[z//7]*v for z,v in enumerate(c))%p
        for pos,e in f:
            if pos>=313:s[(pos-313)//7]=(s[(pos-313)//7]-e)%p
        if s[0]==s[1]==0:
            assert not any(c);zero+=1 # last 14 multiplications are not executed
        else:assert decode(s)==c
    return dict(tested_fault_patterns=len(tests),clean_path_patterns=zero)
if __name__=='__main__':
    data={'base':313,'clean':327,'two_faults_max':341,'finite_field':p}
    if '--examples-only' not in sys.argv:data.update(replay())
    data.update(simulate());print(json.dumps(data,indent=2))
