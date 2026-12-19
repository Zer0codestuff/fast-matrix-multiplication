"""Direct-sum rank checks for macro-core rectangles and the residual seed span."""
from pathlib import Path
from itertools import product
import argparse,json,time,collections
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('core',type=Path);p.add_argument('out',type=Path);a=p.parse_args();tick=time.monotonic();Z=json.loads(a.source.read_bytes());T=json.loads(a.core.read_bytes());N=json.loads(Path(Z['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);dims=[len(N[k][0])for k in 'uvw'];d=dims[v];K=set()
 for f in [Z['source']]+[r['file']for r in Z['sources']]:
  for S in read(Path(f)):K.update((x[u],x[v])for x in S)
 def dense(x,y):return sum(y<<(d*i)for i in pos(x))
 def basis(P):
  R={}
  for x in P:add(R,x,0)
  return R
 A=[{c['mode_permutation'][i]:p for i,p in enumerate(c['lift_columns'])}for c in T['cores']];C=[(basis(x[u]),basis(x[v]))for x in A];Sp=[list(dense(a,b)for a in x[u]for b in x[v])for x in A];
 def belongs(x,B):return in_span(B,x)
 K1={x for x in K if not any(belongs(x[0],B)and belongs(x[1],C0)for B,C0 in C)};Y=[dense(*p)for p in K1];Y0=basis(Y);E=basis(q for x in Sp for q in x);F=basis([*Y,*[q for x in Sp for q in x]]);assert len(F)==Z['rank'];
 for X in Sp:assert len(basis(X))==len(X)
 U=basis(a for x in A for a in x[u]);V=basis(a for x in A for a in x[v]);
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),core=str(a.core),pair=Z['pair'],factor_dims=dims,rectangles=[(x[u],x[v])for x in A],core_coordinate_span_dims=[len(U),len(V)],dictionary_literals=len(K),nonrectangular_literals=len(K1),core_pair_dims=list(map(len,Sp)),core_joint_span=len(E),residual_span=len(Y0),total_span=len(F),core_residual_overlap=len(E)+len(Y0)-len(F),residual_basis=list(map(hex,[r for r,g in Y0.values()])),scope='Whole rectangular core subspaces plus every seed dyad not lying in one of these rectangles; ranks computed in actual binary ambient pair coordinates. A direct sum of linear spans alone does not force rank-one atoms to stay in one span. The next cross-atom SAT tests that precisely.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],rectangles=list(map(len,Sp)),core_modes=(len(U),len(V)),residual=len(Y0),total=len(F),overlap=len(E)+len(Y0)-len(F),elapsed=time.monotonic()-tick),flush=True)
if __name__=='__main__':main()
