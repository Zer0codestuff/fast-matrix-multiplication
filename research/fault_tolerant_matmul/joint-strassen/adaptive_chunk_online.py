"""Preserved tiled matrix multiplication with two-fault adaptive joint correction."""
from strassen import U,V,W,F
from itertools import product,combinations
import json,random,math
Z=(0,)*4
def lin(cs,xs):return tuple(sum(a*b[j] for a,b in zip(cs,xs)) for j in range(4))
def mul(a,b):
    e,f,g,h=b;x,y,z,w=a
    return (x*e+y*g,x*f+y*h,z*e+w*g,z*f+w*h)
def fold(M,word,a,b):
    v=1
    for bit,j in enumerate(reversed(word)):v*=M[j][2*((a>>bit)&1)+((b>>bit)&1)]
    return v
def build(n,k):
    blocks=n//k; h=k.bit_length()-1; bank=[]
    words=list(product(range(7),repeat=h))
    for g in range(blocks):
        here=[]
        for i,j in product(range(blocks),repeat=2):
            for word in words:
                out=[0]*(n*n);ua=[];vb=[]
                for a,b in product(range(k),repeat=2):
                    u=fold(U,word,a,b);v=fold(V,word,a,b)
                    if u:ua.append(((k*i+a)*n+k*g+b,u))
                    if v:vb.append(((k*g+a)*n+k*j+b,v))
                    out[(k*i+a)*n+k*j+b]=fold(W,word,a,b)
                here.append((ua,vb,out))
        bank.append(here)
    # Four generic rank-one rows; all independent minors are guaranteed by K.
    K=1+math.factorial(4)*max(sum(abs(x) for x in w) for b in bank for u,v,w in b)**4
    H=[([K**(e*i) for i in range(n)],[K**(e*n*j) for j in range(n)]) for e in range(1,5)]
    def dot(w,a,b):return sum(x*a[z//n]*b[z%n] for z,x in enumerate(w))
    ws=[[w for u,v,w in h]+[[0]*(n*n) for _ in H] for h in bank]
    I=[tuple(int(i==j) for i in range(len(H))) for j in range(len(H))]
    cs=[[tuple(dot(w,a,b) for a,b in H) for u,v,w in h]+I for h in bank]
    return bank,H,ws,cs
def solve(sig,cols,maxf):
    if all(v==Z for v in sig):return []
    for i,c in enumerate(cols):
        nv=next((j for j,v in enumerate(c[:len(sig)]) if v),None)
        if nv is None:continue
        x=lin([F(1,c[nv])],[sig[nv]])
        if all(lin([a],[x])==v for a,v in zip(c,sig)):return [(i,x)]
    assert maxf>=2
    for i,j in combinations(range(len(cols)),2):
        a,b=cols[i],cols[j]
        nz=next(((p,q) for p,q in combinations(range(len(sig)),2) if a[p]*b[q]!=a[q]*b[p]),None)
        if nz is None:continue
        p,q=nz;d=a[p]*b[q]-a[q]*b[p]
        x=lin([F(b[q],d),F(-b[p],d)],[sig[p],sig[q]])
        y=lin([F(-a[q],d),F(a[p],d)],[sig[p],sig[q]])
        if all(lin([v,w],[x,y])==z for v,w,z in zip(a,b,sig)):return [(i,x),(j,y)]
    raise AssertionError('No valid support')
def correct(A,B,op,n,k,model):
    bank,H,ws,cs=model
    def load(terms,var):return lin([v for j,v in terms],[var[j] for j,v in terms])
    load_groups=[[op(load(u,A),load(v,B)) for u,v,w in group] for group in bank]
    Y=[[lin([w[z] for u,v,w in group],ps) for z in range(n*n)] for group,ps in zip(bank,load_groups)]
    def q(g,e):
        a,b=H[e]
        aa=[lin(a,A[h::n]) for h in range(k*g,k*(g+1))]
        bb=[lin(b,B[n*h:n*h+n]) for h in range(k*g,k*(g+1))]
        return lin([1,-1],[lin([x*y for x in a for y in b],Y[g]),lin([1]*k,[op(x,y) for x,y in zip(aa,bb)])])
    sig=[[q(g,e) for e in range(2)] for g in range(len(bank))]
    reps=[solve(s,cs[g],2) for g,s in enumerate(sig)]
    ms=list(map(len,reps));dominant=[g for g,m in enumerate(ms) if m>sum(ms)-m]
    assert len(dominant)<=1 and sum(ms)<=2
    if dominant:
        g=dominant[0];budget=2-sum(ms)+ms[g]
        sig[g].extend(q(g,e) for e in range(2,2*budget))
        reps[g]=solve(sig[g],cs[g],budget)
    for g,rep in enumerate(reps):
        Y[g]=[lin([1]+[-ws[g][i][z] for i,v in rep],[x]+[v for i,v in rep]) for z,x in enumerate(Y[g])]
    return [lin([1]*len(bank),ys) for ys in zip(*Y)]
def exercise(n,k):
    bank,H,ws,cs=model=build(n,k)
    r=random.Random(652023);A=[tuple(r.randrange(-3,4) for _ in range(4)) for i in range(n*n)];B=[tuple(r.randrange(-3,4) for _ in range(4)) for i in range(n*n)]
    C=[lin([1]*n,[mul(A[n*i+j],B[n*j+l]) for j in range(n)]) for i,l in product(range(n),repeat=2)]
    assert any(mul(a,b)!=mul(b,a) for a,b in zip(A,B))
    first=len(bank[0]);R=sum(map(len,bank));clean=R+2*n;worst=clean+2*k
    e=(1,3,-2,7);f=(4,-4,0,9)
    cases=[{}, {0:e,2:f}, {0:e,first:f}, {0:e,clean:f}, {R:e,R+k:f}, {R:e,clean:f}, {R:e,R+2*k:f}]
    counts=[]
    for wrong in cases:
        calls=[0]
        def op(a,b):
            j=calls[0];calls[0]+=1
            return lin([1,1],[mul(a,b),wrong.get(j,Z)])
        result=correct(A,B,op,n,k,model)
        assert result==C and calls[0]<=worst,(n,k,wrong,calls)
        counts.append(calls[0])
    assert counts[0]==clean and counts[1]==worst and counts[2]==clean and counts[3]==worst
    return {'size':n,'width':k,'base':R,'clean':clean,'max_adaptive':worst,'minimum_fixed_max':R+4*n,'physical_cases':counts}
if __name__=='__main__':print(json.dumps({'noncommutative_rational_block_replays':[exercise(4,1),exercise(4,2),exercise(8,2)]},indent=2))
