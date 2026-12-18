"""Materialize the scoped closure recipe 39x43x53 with 41,867 products."""
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from math import gcd,lcm,prod
import gzip,json,re,sys
from itertools import product
from merge_weighted_pairs_exact import load,read,write,normalize,norm
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
RAW=ROOT/'.local/ref/renew'

def pack(shape,terms):
    out=[]
    for w,A in terms:
        # Keep each factor sparse, primitive integer and exactly weighted.
        B=[]
        for X in A:
            q,V=normalize({i:F(v) for i,v in X.items() if v});w*=q;B.append(V)
        if w:out.append((w,tuple(B)))
    return shape,out

def Smirnov40():
    J=json.load(open(RAW/'solven.json'))['schemes']
    S=[s for s in J if s.get('format')==[3,3,6] and s.get('rank')==40 and not s.get('commutative') and 'Q' in s.get('fields',[]) and s.get('multiplications')]
    Z=next((x for x in S if 'Smirnov' in x.get('source','')),S[0]);shape=(3,3,6);W=defaultdict(dict);A=[]
    def extract(L,c):
        st=L.replace(' ','')
        rr=r'([+-]?)([\d.]*)(?:\*)?'+r'm(\d+)' if c=='m' else r'([+-]?)([\d.]*)(?:\*)?'+c+r'(\d)(\d)'
        out={}
        for q in re.finditer(rr,st):
            p=q.groups();a=(-1 if p[0]=='-' else 1)*F(p[1] or '1');k=tuple(int(x)-1 for x in p[2:]);out[k]=a
        return out
    for s in Z['multiplications']:
        H=[extract(s,c) for c in ('a','b')]
        A.append([{i*a+j:v for (i,j),v in U.items()} for U,a in zip(H,(3,6))])
    for s in Z['elements']:
        l,r=s.split('=',1);p=re.search(r'c(\d)(\d)',l);i,j=(int(a)-1 for a in p.groups())
        for (u,),w in extract(r,'m').items():W[u][j*3+i]=w
    F0=pack(shape,[(F(1),(*H,W[i])) for i,H in enumerate(A)])
    assert len(F0[1])==40
    return F0,dict(source=Z['source'],catalogued_file=Z['file'],shape=shape,rank=40)

def Orly203():
    p=ROOT/'.local/ref/FastMatrixMultiplication/schemes/known/avivorly/3x7x13_m203_Q.json'
    J=json.load(open(p));shape=tuple(J['n']);m,n,q=shape
    def dense(a):return {i:F(v) for i,v in enumerate(a) if v}
    def out(a):return dense(a)
    G=pack(shape,[(F(1),(dense(A),dense(B),out(C))) for A,B,C in zip(J['u'],J['v'],J['w'])]);assert len(G[1])==203
    return G,dict(source='Aviv Orly',shape=shape,rank=203,repo='dronperminov/FastMatrixMultiplication public mirror',local_primary_checksum=__import__('hashlib').sha256(p.read_bytes()).hexdigest())

def naive(a,b,c):
    return (a,b,c),[(F(1),(((i*b+j,1),),((j*c+k,1),),((k*a+i,1),))) for i,j,k in product(range(a),range(b),range(c))]

def permute(A,Q):
    shape,T=A;s=tuple(shape[i] for i in Q);out=[]
    for w,V in T:
        X=[]
        for j in range(3):
            u,v=Q[j],Q[(j+1)%3]
            if (u+1)%3==v:
                X.append(V[u])
            else:
                assert (v+1)%3==u
                X.append(tuple(sorted(((k%shape[u])*shape[v]+k//shape[u],a) for k,a in V[v])))
        out.append((w,tuple(X)))
    return s,out

def kron(A,B):
    a,U=A;b,V=B;c=tuple(x*y for x,y in zip(a,b));W=[]
    for (q,A0),(r,B0) in product(U,V):
        X=[]
        for i in range(3):
            j=(i+1)%3;Z=[]
            for (p,s),(m,t) in product(A0[i],B0[i]):
                ur,uc=divmod(p,a[j]);vr,vc=divmod(m,b[j]);Z.append(((ur*b[i]+vr)*c[j]+uc*b[j]+vc,s*t))
            X.append(tuple(sorted(Z)))
        W.append((q*r,tuple(X)))
    return c,W

def output_block_split(A,B):
    a,U=A;b,V=B;assert a[:2]==b[:2];c=(a[0],a[1],a[2]+b[2]);R=[]
    for s,Z,o in ((a,U,0),(b,V,a[2])):
        for w,(X,Y,W) in Z:
            f=tuple(((k//s[2])*c[2]+k%s[2]+o,t) for k,t in Y);g=tuple((k+c[0]*o,t) for k,t in W)
            R.append((w,(X,f,g)))
    return c,R

def loadnative(p):
    with gzip.open(p,'rt') as s:h,n=load(s);Q=list(map(read,s));assert len(Q)==n;return h,Q

def save(Z,name):
    shape,T=Z
    with open(HERE/name,'wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as out:
        out.write((' '.join(map(str,('FMMQ1',*shape,len(T))))+'\n').encode())
        for w,V in T:write(out,w,V)

def run(flag):
    S,ms=Smirnov40();Z,mz=Orly203()
    save(S,'composition-leaf-3x3x6-m40-Q.txt.gz');save(Z,'composition-leaf-3x7x13-m203-Q.txt.gz')
    if flag=='leaves':return
    B=permute(output_block_split(kron(S,permute(Z,(0,2,1))),naive(9,39,1)),(1,2,0));assert B[0]==(39,43,9) and len(B[1])==8471
    inputname='39x44x43_m33396_Q_orbit_native_a2-final2.txt.gz';E=permute(loadnative(HERE/inputname),(0,2,1))
    G=output_block_split(E,B);assert G[0]==(39,43,53) and len(G[1])==41867
    file='39x43x53_m41867_Q_E20_composed.txt.gz';save(G,file)
    (HERE/'39x43x53_m41867_Q_E20_composed.json').write_text(json.dumps(dict(shape=G[0],rank=len(G[1]),file=file,
       construction='39x43x44 E20 d22 + output width 9. Width-9 leaf is cyclic relabeling of 9x39x43 = 3x3x6 ⊗ 3x13x7 + output width 1 naive.',source_input=inputname,supplied_leaves=[ms,mz]),indent=2))
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'compose')
