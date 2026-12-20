"""Reproduce the ordinary cap96 leaves from published exact formulas and the E49/E50 stencil."""
from pathlib import Path
from itertools import product,permutations,accumulate
from fractions import Fraction as F
from collections import Counter,defaultdict
import hashlib,gzip,sys,time,json,urllib.request
from sympy import Matrix
import materialize_B_E35_76_nested_public_leaves as B
from install_E51_column_aggregate import load,read,normalize
from E35_odd_triangle_star_potential_materialize import verify
from compose_E20_exact_rectangular import permute,kron,pack
from materialize_even_star_catalog53_children import PIN as ORLY,ROOT
from verify_even_star_large_ordinary import run as verify_many
HERE=Path(__file__).parent

def open_source(q,url):
    p=Path(q)
    if not p.is_file():p.write_bytes(urllib.request.urlopen(url,timeout=18).read())
    D=p.read_bytes();J=json.loads(gzip.decompress(D) if q.endswith('.gz')else D)
    return J,hashlib.sha256(D).hexdigest()

def frompublic(q,pin=None):
    Path0=Path(q['file']);A=Path0.read_bytes();assert hashlib.sha256(A).hexdigest()==q['sha256']
    J=json.loads(gzip.decompress(A)if Path0.suffix=='.gz'else A)
    S=tuple(J['n']);r=J['m'];L=[]
    if 'u' in J:
        for i in range(r):
            F0=[tuple((j,F(x))for j,x in enumerate(J[c][i])if x)for c in 'uvw']
            L.append((F(1),tuple(dict(W)for W in F0)))
    else:
        for i in range(r):
            F0=[tuple((j,F(x))for j,x in zip(J[c+'_sparse'][str(i)]['i'],J[c+'_sparse'][str(i)]['c'],strict=True)if x)for c in 'uvw']
            L.append((F(1),tuple(dict(W)for W in F0)))
    S,U=pack(S,L);assert len(U)==r
    J0=B.emit(S,U,'CSTAR-CAP96-PUBLIC-'+q['provider']);A0=J0['archive'];R=Path(A0.removesuffix('.txt.gz')+'.verify.log')
    if not R.is_file():verify_many([A0])
    J0.update(public_url=q['url'],source_hash=q['sha256'],verification=R.name);return (S,r,A0),J0

def stencil(g,fl):
    J=json.loads((HERE/'../astra-E/E48-exact-outer-rational-gauge-masks.json').read_text())[g]
    q,T=B.cat(J['source']['file'],True);H=[Matrix(J['flags'][j][1][h][1])for j,h in enumerate(fl)];I=[W.inv()for W in H]
    X=B.from_matrices(q,[tuple(I[j]*Z[j]*H[(j+1)%3]for j in range(3))for Z in T]);return X,J['source']['file']

def outer_cost(S,T,W,leaves):
    C=[]
    for wt,G in T:
        f=tuple(tuple((i//S[(k+1)%3],i%S[(k+1)%3],c)for i,c in W)for k,W in enumerate(G))
        K=tuple(min(max(W[k][a]for a,b,c in f[k]),max(W[k][b]for a,b,c in f[k-1]))for k in range(3))
        if tuple(sorted(K))not in leaves:return None
        X=leaves[tuple(sorted(K))];C.append((X[0],K,X[1]))
    return sum(c[0]for c in C),C

def reuse(S,r,label):
    f=HERE/('x'.join(map(str,S))+f'_m{r}_Q_B-C-lower76-{label}.txt.gz')
    if not f.is_file():return None
    h=f.with_name(f.name.removesuffix('.txt.gz')+'-independent-verification.json')
    if not h.is_file(): return None
    Q=json.loads(h.read_bytes())
    try:R=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest()
    except EOFError:return None
    if R!=Q['sha256_uncompressed'] or Q['verification']['violations']:return None
    return dict(shape=S,archive=f.name,rank=r,sha256_uncompressed=R,verification=h.name)

def incomp(S,T,W,leaves,rank,label,quiet=False):
    a=outer_cost(S,T,W,leaves)
    if not a or a[0]!=rank:return None
    eq=B.cert(S,T);D=tuple(map(sum,W));cached=reuse(D,rank,label)
    if cached:
        leaves[tuple(sorted(D))]=(rank,cached['archive']);return cached
    pr=tuple(tuple(accumulate((0,*x)))for x in W);V=[];L=[]
    for j,((w,G),(r,K,path)) in enumerate(zip(T,a[1],strict=True)):
        S0,U=B.orient(B.raw(path),K);assert S0==K and len(U)==r
        TT=[]
        for k,Z in enumerate(G):
            n=(k+1)%3;s=S[n];AA=[(h//s,h%s,c)for h,c in Z]
            TT.append([tuple(((pr[k][a]+x)*D[n]+pr[n][b]+y,c)for a,b,c in AA if x<W[k][a]and y<W[n][b])for x,y in product(range(K[k]),range(K[n]))])
        p0=len(V)
        for t,H0 in U:
            wt=w*t;Y=[]
            for Z,slot in zip(H0,TT,strict=True):
                C=defaultdict(F)
                for i,u in Z:
                    for h,v in slot[i]:C[h]+=u*v
                z,X=normalize(C)
                if not z:break
                wt*=z;Y.append(tuple(X))
            if len(Y)==3:V.append((wt,tuple(Y)))
        L.append(dict(id=j,shape=K,nominal=r,live=len(V)-p0,source=path))
    assert len(V)==rank
    Y=B.emit(D,V,'CSTAR-CAP96-'+label);Y.update(basis_outer_exact=eq,leaves=L,widths=W);verify_many([Y['archive']])
    if not quiet:print('nested',D,rank,Y['archive'],flush=True)
    leaves[tuple(sorted(D))]=(rank,Y['archive']);return Y

def bud(U,G,inners,leaves):
    S,T=B.raw(U);assert S==(3,4,8)
    d0=tuple(x*y for x,y in zip(S,G));cached=reuse(d0,8610,'CSTAR-CAP96-15bud2-plus-15bud3')
    if cached:
        leaves[tuple(sorted(d0))]=(8610,cached['archive']);return cached
    pkt=defaultdict(list)
    for w,V in T:pkt[tuple(V[0])].append((w,V[1],V[2]))
    assert Counter(map(len,pkt.values()))=={2:15,3:15}
    D=tuple(x*y for x,y in zip(S,G));W=[]
    for A,V in pkt.items():
        K=(G[0],G[1],G[2]*len(V));_,X=B.orient(B.raw(inners[len(V)]),K)
        def scatter(l,h):
            k=(l+1)%3;x,y=divmod(h,K[k])
            if l==0:
                return ((((i//S[1])*G[0]+x)*D[1]+(i%S[1])*G[1]+y,a)for i,a in A)
            if l==1:
                g,j=divmod(y,G[2]);H=V[g][1]
                return ((((i//S[2])*G[1]+x)*D[2]+(i%S[2])*G[2]+j,a)for i,a in H)
            g,j=divmod(x,G[2]);z,B0,H=V[g]
            return ((((i//S[0])*G[2]+j)*D[0]+(i%S[0])*G[0]+y,z*a)for i,a in H)
        for t,L in X:
            U=[]
            for l,Q in enumerate(L):
                F0=defaultdict(F)
                for h,v in Q:
                    for j,c in scatter(l,h):F0[j]+=c*v
                u,Z=normalize(F0);assert u;t*=u;U.append(tuple(Z))
            W.append((t,tuple(U)))
    N=B.emit(D,W,'CSTAR-CAP96-15bud2-plus-15bud3');assert N['rank']==8610;verify_many([N['archive']]);N.update(outer='Perminov 3x4x8/r75',bud_sizes={2:15,3:15},inners=inners)
    leaves[tuple(sorted(D))]=(8610,N['archive']);return N

def run():
    t0=time.monotonic();R0=Path('B-E35-ODD-TRIANGLE-ONE-DEFECT-PRIOR-LEAF-PATHS.json');prefix=json.loads(R0.read_bytes());L={tuple(sorted(q['shape'])):(q['rank'],q['file'])for q in prefix};O={}
    P='b764e5cabd3f215af00368b3f06a16319b82cae9';U=f'https://raw.githubusercontent.com/dronperminov/FastMatrixMultiplication/{P}/'
    e='B-Cstar-outercap96-Perminov-6x7x8_m238_ZT.json';url=U+'schemes/results/ZT/6x7x8_m238_ZT.json';Q,sha=open_source(e,url)
    seeds=json.loads(Path('B-CSTAR-CAP96-PUBLIC-OCTETS.json').read_bytes())+[dict(provider='Perminov',file=e,url=url,sha256=sha)]
    for q in seeds:
        (S,r,f),Y=frompublic(q);L[tuple(sorted(S))]=(r,f);O[f]=Y
    for S,r,p in [((3,3,6),40,'3x6x3_m40_Q_B-C-lower76-upper-anchor-primitive40.txt.gz'),((3,4,6),54,'3x6x4_m54_Q_B-C-lower76-upper-anchor-primitive54.txt.gz'),((9,12,18),1160,'9x12x18_m1160_Q_B-C-lower76-lambda-E49-kron40x29.txt.gz'),((9,17,18),1564,'9x17x18_m1564_Q_B-pinned-band-leaf.txt.gz'),((9,18,18),1600,'9x18x18_m1600_Q_B-C-lower76-anchor-E49-9x18x18.txt.gz'),((9,16,18),1501,'9x16x18_m1501_Q_B-pinned-band-leaf.txt.gz')]:L[S]=(r,p)
    aa=B.cat('known/section6/3x4x6-r54-alphaevolve-c197868.json')
    bb=B.cat('known/section5/3x3x5-r36-perminov_c178_ZT-7a05540.json')
    Y=B.emit(*bb,'CSTAR-CAP96-r36');verify_many([Y['archive']]);L[(3,3,5)]=(36,Y['archive']);O[Y['archive']]=Y
    Z=B.emit(*kron(B.orient(B.raw(L[(3,3,6)][1]),(3,3,6)),B.orient(bb,(3,5,3))),'CSTAR-CAP96-r40x36');assert Z['rank']==1440;verify_many([Z['archive']]);L[(9,15,18)]=(1440,Z['archive']);O[Z['archive']]=Z
    E=stencil(0,(0,0,0))[0]
    for W,r,f in [(((9,9),(18,11),(16,16)),8965,(0,0,0)),(((9,9),(17,12),(18,15)),9204,(0,0,3)),(((9,9),(18,15),(18,15)),10152,(0,0,0)),(((3,3),(4,3),(6,6)),336,(0,0,0))]:
        E=stencil(0,f)[0];Z=incomp(*E,W,L,r,'E49-NESTED');assert Z is not None,(W,r);O[Z['archive']]=Z
    Q29=B.cat('known/section4/3x3x4-r29-perminov_cr92_cn134_ZT_reduced-199f3fe.json')
    Y=B.emit(*Q29,'CSTAR-CAP96-r29')
    assert Y['rank']==29
    L[(3,3,4)]=(29,Y['archive'])
    O[Y['archive']]=Y
    if (9,9,10)not in L:
        H=B.cat('constructed/section3/2x3x3-r15-hk71-d169dc7.json')
        Z=None
        for W in (((4,6),(3,3,3),(3,3,3)),((6,4),(3,3,3),(3,3,3))):
            Z=incomp(*H,W,L,534,'HK-NESTED534')
            if Z:break
        assert Z;O[Z['archive']]=Z
    H=B.orient(B.cat('constructed/section3/2x3x3-r15-hk71-d169dc7.json'),(3,3,2))
    Z=B.emit(*kron(H,B.orient(B.raw(L[(3,3,6)][1]),(3,3,6))),'CSTAR-CAP96-HK40');assert Z['rank']==600;verify_many([Z['archive']]);L[(9,9,12)]=(600,Z['archive']);O[Z['archive']]=Z
    E=stencil(6,(0,0,2))[0];Z=None
    for b,c in product(sorted(set(permutations((10,9,9)))),sorted(set(permutations((12,12,9))))):
        Z=incomp(*E,((9,9),b,c),L,8912,'E50-BALANCED-HK')
        if Z:break
    assert Z;O[Z['archive']]=Z
    Z=bud(L[(3,4,8)][1],(6,7,4),{2:L[(6,7,8)][1],3:L[(6,7,12)][1]},L);O[Z['archive']]=Z
    L.update({(32,33,33):(15330,'../astra-E/32x33x33_m15330_Q_odd_LITA_successive_defect_fill.txt.gz'),(32,32,33):(14753,'../astra-E/32x32x33_m14753_Q_odd_LITA_successive_defect_fill.txt.gz'),(28,32,32):(13658,'../astra-C/28x32x32_m13658_triangle_bridge_Q.txt.gz'),(29,32,32):(13811,'../astra-C/29x32x32_m13811_triangle_bridge_Q.txt.gz')})
    extra=[dict(shape=S,rank=r,file=f)for S,(r,f)in sorted(L.items())];R0.write_text(json.dumps(extra,indent=2)+'\n')
    Path('B-E35-ODD-TRIANGLE-EXACT-CAP96-NESTED-LEAF-REPLAY.json').write_text(json.dumps(dict(records=O,seconds=time.monotonic()-t0),indent=2)+'\n')
if __name__=='__main__':run()
