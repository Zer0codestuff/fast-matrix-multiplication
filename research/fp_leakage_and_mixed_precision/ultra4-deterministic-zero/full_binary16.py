"""Finite engineering check of actual binary16 A255 shared-DAG and direct kernels."""
from pathlib import Path
from bisect import bisect_left
from fractions import Fraction
import hashlib,json,random,itertools,sys,gzip
from verify_witnesses import load,CANON
P=Path(__file__).resolve().parent
SCALE=2**24
GUIDE=P.parent/'astra-A'/'FMM-A257-native313-ternary-add-only-DAG.json'
def rounded(z,den=1):
    if not z:return 0
    sg=1 if z>0 else -1;z=abs(z)
    # Do not rely on overflow/underflow cases to find a spurious nonzero.
    if z<1024*den or z>CANON[-1]*den:raise OverflowError('outside normal exact-operand range')
    i=bisect_left(CANON,z//den)
    if CANON[i]*den<z:i+=1
    if CANON[i]*den==z:return sg*CANON[i]
    r=CANON[i]*den-z;l=z-CANON[i-1]*den
    return sg*(CANON[i-1] if l<r or l==r and (i-1)%2==0 else CANON[i])
def dag():
    f=GUIDE.read_bytes();assert hashlib.sha256(f).hexdigest()=='27ffc7ba5e888df90b3e455a95183f0ee41f6c981aa12a52b4c1e980a883fae2'
    s=json.loads(f)['schemes'][1];S=s['stages']
    assert [len(q['gates_signed_binary_adds']) for q in S]==[401,457,615]
    def make(q):
        def run(x):
            z=[0]+x
            def take(i):return z[i] if i>=0 else -z[-i]
            for a,b in q['gates_signed_binary_adds']:z.append(rounded(take(a)+take(b)))
            return [take(i)for i in q['outputs_signed_refs']]
        return run
    u,v,w=map(make,S)
    return lambda A,B: w([rounded(x*y,SCALE)for x,y in zip(u(A),v(B))])

def direct(T):
    U,V,W=T
    def make(Q):
        O=[[(i,x)for i,x in enumerate(z)if x]for z in Q]
        def run(a):
            p=[]
            for l in O:
                z=[a[i]*x for i,x in l]
                while len(z)>1:z=[rounded(z[i]+z[i+1])if i+1<len(z)else z[i]for i in range(0,len(z),2)]
                p.append(z[0]if z else 0)
            return p
        return run
    u,v,w=map(make,(U,V,list(zip(*W))))
    return lambda A,B: w([rounded(x*y,SCALE)for x,y in zip(u(A),v(B))])
def cached():
    return json.loads((P/'audit.json').read_text())['cases']

def replay_witness(f,W):
    mode,g,s,A,B,z=f;k,i=divmod(g,7)
    assert all(1024<=abs(x)<=2047 for x in A+B if x)
    if mode==0:assert [j for j,x in enumerate(A)if x]==[s] and s//7!=i
    else:assert [j for j,x in enumerate(B)if x]==[s] and s%9!=k
    assert sum(A[i*7+j]*B[j*9+k]for j in range(7))==0
    v=W([t*16384 for t in A],[t*16384 for t in B])[g]
    assert v==z!=0
def collect(K,S):
    out=[]
    for mode,s,p in S['one_sparse_witnesses']:
        g=p['output_trace_index'];a=p['A_numerators'];b=p['B_numerators']
        def go(a,b):
            try:return K([t*16384 for t in a],[t*16384 for t in b])[g]
            except OverflowError:return 0
        z=go(a,b)
        if not z:
            rng=random.Random(13747+31*g+657*s)
            strong=a if mode==0 else b
            for _ in range(80):
                src=[(1024+rng.randrange(1024))*(1 if rng.getrandbits(1)else -1)for _ in range(len(b) if mode==0 else len(a))]
                a,b=(strong,src) if mode==0 else (src,strong);z=go(a,b)
                if z:break
        if z:
            f=[mode,g,s,a,b,z];replay_witness(f,K);out.append(f)
    return out

if __name__=='__main__':
    refs={a:b for a,b,c in load()};S=cached()
    modes={'A255 shared 1473-add DAG':(dag,'A255 ternary 313'),
           'A255 balanced direct':(lambda:direct(refs['A255 ternary 313']),'A255 ternary 313'),
           'Phase 313 balanced direct':(lambda:direct(refs['Phase-controller ternary 313']),'Phase-controller ternary 313')}
    path=P/'full_binary16.json.gz'
    ans=json.loads(gzip.decompress(path.read_bytes()))if '--verify' in sys.argv else {}
    for nam,(W,seed) in modes.items():
        w=W()
        if nam not in ans:ans[nam]=collect(w,S[seed])
        else:
            for d in ans[nam]:replay_witness(d,w)
        print(nam,[sum(f[0]==c for f in ans[nam])for c in (0,1)],flush=True)
    if '--verify' not in sys.argv:path.write_bytes(gzip.compress(json.dumps(ans,separators=(',',':')).encode(),mtime=0))
