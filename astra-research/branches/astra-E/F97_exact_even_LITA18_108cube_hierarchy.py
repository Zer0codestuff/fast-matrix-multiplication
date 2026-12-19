"""Compact exact F95 demonstration: <108^3> in 451290 products."""
from pathlib import Path
from itertools import product,permutations
from fractions import Fraction as F
import hashlib,json,re,gzip
from F04_materialize_grouped_outer import put,from_file
from compose_E20_exact_rectangular import pack,kron,Smirnov40
from F86_compile_five_stock_sources import exported
from merge_weighted_pairs_exact import norm
from five_cut_transport import labels,ROOT
p=Path(__file__).parent

def dump(Z,relabel):
 h,T=Z;n=len(T);dest=p/('x'.join(map(str,h))+f'_m{n}_Q_F97-inner.txt.gz');a=dict(shape=h,rank=n,artifact=dest.name,sha=put(dest,h,n,iter(T)),lineage=relabel);print(a,flush=True);return a

def lil():
 n=6;X=[];raw=(p/'F83-KMW-666.exp').read_text();A='abc'
 for line in raw.splitlines():
    if not line.strip():continue
    V=[]
    for S,c in zip(re.findall(r'\(([^()]*)\)',line.replace(' ','')),A,strict=True):
       V.append({(int(i)-1)*n+(int(j)-1):F(-1 if s=='-'else 1)for s,i,j in re.findall(r'([+-]?)'+c+r'(\d)(\d)',S)})
    X.append((F(1),tuple(V)))
 assert len(X)==153
 return dump(pack((6,6,6),X),'KMW primary explicit 6×6×6/153, checked all 46656 in F85')

def large():
 S,src=Smirnov40();Z=ROOT/'.local/ref/FastMatrixMultiplication/schemes/known/alpha_tensor/2x2x2_m7_ZT.json';T=exported(Z);K=kron(T,S);assert K[0]==(6,6,12)and len(K[1])==280
 return dump(K,'exact coordinate product: ternary Strassen7 × rational Smirnov (3,3,6)/40')

def run():
 leaves=(lil(),large());h=(18,)*3;f=p/'18x18x18_m3022_Q_F86-stock.txt.gz';_,T=from_file(f,h);n=18;d=n//2;R=len(T);A0=labels(d);assert len(A0)==R==3022;I={z:i for i,z in enumerate(A0)};G=set();mode=[0]*3;cert=[]
 for i,j in product(range(d),repeat=2):
    if i==j or (i,j)==(0,1):continue
    for r in range(3):
       q=(r+1)%3;vertices=[I[('edge',(i,j),(z,))]for z in (r,3+r,9+q,6+q)];modes=[(-r)%3,(1-r)%3,(2-r)%3]
       for u,v,h in zip(vertices,vertices[1:],modes):
          assert norm(T[u][1][h])[0]==norm(T[v][1][h])[0],(vertices,modes,u,v,h)
       for a,b,h in ((vertices[0],vertices[1],modes[0]),(vertices[2],vertices[3],modes[2])):
          assert a not in G and b not in G;G.update((a,b));mode[h]+=1;cert.append(dict(terms=[a,b],shared_factor=h,concat_axis=(h+2)%3))
 assert mode==[142,142,142];N=108;base=153;addon=280;nr=len(cert);rank=(R-2*nr)*base+nr*addon;assert rank==451290
 z=dict(shape=[N]*3,rank=rank,padded_crops=[[92,103,105]],uniform_widths=[6]*3,outer_shape=[n]*3,outer_rank=R,outer_file=f.name,outer_sha=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest(),inner=leaves,group_count=nr,pair_modes=mode,single_count=R-2*nr,ordinary_rank_same_stencil=R*base,single_mode_rank_same_stencil=R*base-213*(2*base-addon),group_tape=cert,scope='exact hierarchical witness, two explicit verified leaves (cyclic transposes allowed); comparison is same outer and same leaf palette, not a global frontier')
 (p/'108x108x108_m451290_Q_F97-LITA18-P4-hierarchical-certificate.json').write_text(json.dumps(z,indent=2)+'\n');print({k:v for k,v in z.items()if k!='group_tape'},flush=True)
if __name__=='__main__':run()
