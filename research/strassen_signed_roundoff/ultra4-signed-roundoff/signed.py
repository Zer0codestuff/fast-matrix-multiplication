"""Deterministic exact scale and signed-triangle certificates for direct ternary FMM."""
from collections import Counter
import gzip,hashlib,itertools,json,math,sys
from fractions import Fraction as Q
from pathlib import Path
P=Path(__file__).resolve().parent
def native():
    f=P.parent/'ultra4-growth-313'/'ternary313-controller.json.gz'
    raw=gzip.decompress(f.read_bytes());assert hashlib.sha256(raw).hexdigest()=='2e1f59e57d326035db68907d44bfc081f4f1048dc13ee9c8f768a46eb0f80e9f'
    d=json.loads(raw);return [d[k] for k in ('left','right','output')],(7,7,9)
def strassen():
    # M1..M7, A/B row-major, C in trace order.
    return [
      [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],
      [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],
      [[1,0,0,1],[0,1,0,-1],[0,0,1,1],[1,1,0,0],[-1,0,1,0],[0,0,0,1],[1,0,0,0]]
    ],(2,2,2)
def sparse(v):return [(i,x) for i,x in enumerate(v) if x]
def brent(T,n):
    A=Counter()
    for u,v,w in zip(*T):
        for (i,p),(j,q),(k,t) in itertools.product(*map(sparse,[u,v,w])):A[i,j,k]+=p*q*t
    a,b,c=n
    for i,j,k in itertools.product(range(a),range(b),range(c)):A[i*b+j,j*c+k,k*a+i]-=1
    assert not any(A.values())
    return a*b*b*c*c*a
def gram(R,N):
    den=math.lcm(*(w.denominator for v,w in R))
    G=[[0]*N for _ in range(N)];dabs=[0]*N
    for v,w in R:
        s=sparse(v);W=int(den*w);n=sum(abs(t) for i,t in s)
        for i,p in s:
            dabs[i]+=abs(p)*W*n
            for j,q in s:G[i][j]+=W*p*q
    return G,dabs,den
def make(G):
    n=len(G);E={(i,j):abs(G[i][j]) for i in range(n) for j in range(i+1,n) if G[i][j]}
    base=[G[i][i]+sum(abs(x) for j,x in enumerate(G[i]) if j!=i) for i in range(n)]
    tri=[]
    for i,j,k in itertools.combinations(range(n),3):
        if G[i][j]*G[i][k]*G[j][k]<0:
            s=min(abs(G[i][j]),abs(G[i][k]),abs(G[j][k]))
            tri.append((s,i,j,k))
    tri.sort(reverse=True);cert=[]
    for _,i,j,k in tri:
        keys=[(i,j),(i,k),(j,k)];w=min(E[e] for e in keys)
        if not w:continue
        for e in keys:E[e]-=w
        for v in (i,j,k):base[v]-=w
        cert.append([i,j,k,w])
    return {'diag':base,'neg_triangles':cert}
def check(G,Y):
    n=len(G);D=Y['diag'];assert len(D)==n and all(type(x)==int and x>=0 for x in D)
    E={(i,j):abs(G[i][j]) for i in range(n) for j in range(i+1,n) if G[i][j]}
    base=[G[i][i]+sum(abs(x) for j,x in enumerate(G[i]) if j!=i) for i in range(n)]
    for i,j,k,t in Y['neg_triangles']:
        assert 0<=i<j<k<n and type(t)==int and t>0 and G[i][j]*G[i][k]*G[j][k]<0
        for e in ((i,j),(i,k),(j,k)):E[e]-=t;assert E[e]>=0
        for q in (i,j,k):base[q]-=t
    assert base==D
    return E
def Qlist(x):return [x.numerator,x.denominator]
def suite(T,n,witness=None):
    eq=brent(T,n);U,V,W=T;out=[];A=list(zip(U,V,W))
    for k in range(n[0]*n[2]):
        u=[];v=[]
        for a,b,w in A:
            if w[k]:
                la,lb=sum(map(abs,a)),sum(map(abs,b));q=Q(1) if n==(2,2,2) else Q(lb,la);z=abs(w[k])
                u.append((a,z*q));v.append((b,z/q))
        e=sum(sum(map(abs,a))*sum(map(abs,b))*abs(w[k]) for a,b,w in A)
        S=[]
        for R,N in ((u,len(U[0])),(v,len(V[0]))):
            g,Da,d=gram(R,N)
            assert (n==(2,2,2) or sum(Da)==e*d)
            y=make(g) if witness is None else witness[k]['left' if R is u else 'right']
            check(g,y)
            assert all(not a or b for a,b in zip(Da,y['diag']))
            ratio=max(Q(a,b) for a,b in zip(Da,y['diag']) if b)
            s=Q(sum(y['diag']),d);t=Q(sum(g[i][i]+sum(abs(q) for j,q in enumerate(g[i]) if j!=i) for i in range(N)),d)
            S.append((y,ratio,s,t))
        (yu,ru,su,tu),(yv,rv,sv,tv)=S
        out.append({'standard':e,'left':yu,'right':yv,'left_ratio_sq':Qlist(ru),'right_ratio_sq':Qlist(rv),'dd_bound_sq':Qlist(tu*tv),'signed_bound_sq':Qlist(su*sv)})
    stats={'standard':max(r['standard'] for r in out),'dd_growth_square':Qlist(max(Q(*r['dd_bound_sq']) for r in out)),
           'signed_growth_square':Qlist(max(Q(*r['signed_bound_sq']) for r in out)),
           'uniform_left_K_square':Qlist(max(Q(*r['left_ratio_sq']) for r in out)),
           'uniform_right_K_square':Qlist(max(Q(*r['right_ratio_sq']) for r in out)), 'equations':eq}
    return {'outputs':out,'metrics':stats}
if __name__=='__main__':
    mode=sys.argv[1]
    T,n=(native if mode=='313' else strassen)()
    f=P/f'signed{mode}.json.gz'
    if '--verify' in sys.argv:
        d=json.loads(gzip.decompress(f.read_bytes()));assert d==suite(T,n,d['outputs'])
    else:
        d=suite(T,n);f.write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
    print(mode,d['metrics'],math.sqrt(float(Q(*d['metrics']['signed_growth_square']))))
