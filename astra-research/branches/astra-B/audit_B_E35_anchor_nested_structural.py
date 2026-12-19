"""Exact archived-nested replay without tensor flattening: leaf factors, routing and outer tensor."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,accumulate
import gzip,json,hashlib,time
from sympy import Matrix
import materialize_B_E35_76_nested_public_leaves as B
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'
L={(9,14,18):'9x14x18_m1358_Q_B-pinned-band-leaf.txt.gz',(9,16,18):'9x16x18_m1501_Q_B-pinned-band-leaf.txt.gz',(9,17,18):'9x17x18_m1564_Q_B-pinned-band-leaf.txt.gz',(9,14,17):'9x14x17_m1305_Q_B-pinned-band-leaf.txt.gz',(9,16,16):'../astra-E/16x16x9_m1380_Q_F21-inner.txt.gz',(9,18,18):'9x18x18_m1600_Q_B-C-lower76-anchor-E49-9x18x18.txt.gz'}
def proof(G,Width,rank):
    S,T=G;checks=B.cert(S,T);D=tuple(map(sum,Width));pref=[tuple(accumulate((0,*U)))for U in Width]
    p=HERE/(('x'.join(map(str,D)))+f'_m{rank}_Q_B-C-lower76-anchor-public-E49.txt.gz')
    h=hashlib.sha256();n=0;slots=[]
    with gzip.open(p,'rt')as f:
        header=f.readline();h.update(header.encode());assert header.split()==['FMMQ1',*map(str,D),str(rank)]
        for t,(w,G0)in enumerate(T):
            z=[tuple((i//2,i%2,v)for i,v in R)for R in G0];K=tuple(min(max(Width[k][a]for a,b,v in z[k]),max(Width[k][b]for a,b,v in z[(k+2)%3]))for k in range(3));src=L[tuple(sorted(K))];_,V=B.orient(B.raw(src),K)
            M=[]
            for k in range(3):
                l=(k+1)%3;M.append([tuple(((pref[k][a]+x)*D[l]+pref[l][b]+y,v)for a,b,v in z[k]if x<Width[k][a]and y<Width[l][b])for x,y in product(range(K[k]),range(K[l]))])
            slots.append((t,K,src,len(V)))
            for z0,Y in V:
                W=[];coef=w*z0
                for k,Z in enumerate(Y):
                    C=defaultdict(int)
                    for i,v in Z:
                        for j,b in M[k][i]:C[j]+=v*b
                    v,Q=B.normalize(C);assert v
                    coef*=v;W.append(tuple(Q))
                line=f.readline();h.update(line.encode());q,z1=B.read(line);assert q==coef and z1==tuple(W),(t,n);n+=1
        assert n==rank and not f.readline()
    return dict(shape=D,archive=p.name,rank=n,exact_outer_entries=checks,exact_row_constructions=n,sha256_uncompressed=h.hexdigest(),individual_leaf_origins=slots,widths=Width)

def run():
 t0=time.monotonic();M=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[0];file=M['source']['file'];S,T=B.cat(file,True)
 F=[Matrix(M['flags'][j][1][0][1])for j in range(3)];I=[W.inv()for W in F]
 G=B.from_matrices(S,[tuple(I[j]*X0[j]*F[(j+1)%3]for j in range(3))for X0 in T]);sub=[];leaves=[]
 for f in L.values():
    p=HERE/(Path(f).name.removesuffix('.txt.gz')+'.verify.log');Q=json.loads(p.read_text());assert Q['violations']==0;leaves.append(dict(archive=f,**Q))
 for W,r in [(((9,9),(18,16),(18,16)),10562),(((9,9),(18,14),(18,17)),10332)]:
    M=proof(G,W,r);M.update(outer_source=file,outer_gauge_flags=[0,0,0]);sub.append(M);print(M,flush=True)
 O=dict(nested=sub,exact=leaves,structurally_verified=True,scope='all archived rank factors reconstructed by exact block routing, outer Brent exact, source leaves directly Brent exact',seconds=time.monotonic()-t0)
 (HERE/'B-E35-PARTIAL-ANCHOR-101877-NESTED-STRUCTURAL-PROOFS.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
