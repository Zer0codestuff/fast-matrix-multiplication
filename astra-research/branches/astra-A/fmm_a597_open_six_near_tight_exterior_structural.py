"""Condense near-tight exterior grade candidates by block GL4 and much cheaper two-mode spans."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import argparse,json
from fmm_a596_open_six_leaf_exterior_image_row_grade import board,pool
from fmm_a546_recursive_support_loss_for_exceptional_quotients import project
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,xor
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates

def gkey(g,bit):
 a=[(g>>(j*bit))&((1<<bit)-1)for j in range(4)];B=eliminate(a);return tuple(normal(B[k],{j:x for j,x in B.items()if j!=k})for k in sorted(B))
def dims(U):return {b:list(eliminate(z).values())for b,z in U.items()}
def merged(A,g):
 V=defaultdict(set)
 for x in set([0,g]):
  for b,Z in A[x].items():V[b].update(Z)
 return V

def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);a=P.parse_args();d=json.loads(a.source.read_text())['records'];q=[x for x in d if not x['rank24']][0];r=q['certificate'];T,F=project(q['factors'],q['dims'],r['section_axis'],tuple(r['kernel']));assert F==[3,4,4];J,B,C=board(T,F)
 U,up=pool(F,J,B,0);W,wp=pool(F,J,C,2)
 def mon(u,v,w):return sum(u<<(12*(j+4*k))for j,k in product(ix(v),ix(w)))
 X=[(u<<(3*i),v,w<<(4*i))for i in range(4)for u,v,w in T]
 Y=[xor(sum(u<<(12*j)for j in ix(v))for u,v,w in X if w>>i&1)for i in range(16)]
 Z=xor(mon(*t)for t in X)
 U0=dims(U[0]);W0=dims(W[0])
 # Pure U-image case: each local allowed U line gives one fixed U×V slice pair.
 U1=[(u,b)for b in U[0]for u in U[0][b]if u<8];assert len(U1)==5 and len(set(b for u,b in U1))==5
 E,R=bx([sum(u<<(3*j)for j in ix(b))for u,b in U1]);
 C0=[coordinates(xor(sum(u<<(3*j)for j in ix(b))for u,b,w in T if w>>i&1),E)for i in range(4)]
 if all(x is not None for x in C0):
  assert len(E)==5
  Wloc=[sum(((x>>j)&1)<<i for i,x in enumerate(C0))for j in range(5)];assert all(Wloc)
 else:Wloc=None
 results=[];C1=Counter()
 # The pure U-image case necessarily costs 5×4, regardless of row extension; only the pure row case remains.
 G={gkey(g,4):g for g in sorted(U)}
 for k,g in G.items():
  A0=merged(U,g);A=dims(A0);I0=eliminate(sum(u<<(12*j)for j in ix(v))for v in A for u in A[v])
  h=sum(bool(normal(y,I0))for y in Y)
  if h: C1['UV_not_contained']+=1;continue
  C1['UV_pass']+=1;K=set(A)&set(W0)
  V=[mon(u,b,w)for b in K for u,w in product(A[b],W0[b])];R1=eliminate(V)
  if normal(Z,R1):C1['full_linear_span_fail']+=1;continue
  C1['full_linear_span_pass']+=1
  results.append(dict(g=g,type=k,U_basis={b:A[b]for b in K},W_basis={b:W0[b]for b in K},u_candidates={b:sorted(A0[b])for b in K},u_span_rank=len(I0),ambient_tensor_span_rank=len(R1)))
 print('pure U factor rank 20',U1,Wloc,'grade orbit total',len(G),dict(C1),'survivors',[(x['g'],x['type'],x['u_span_rank'])for x in results],flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),local_leaf=T,dims=F,U_orbits=len(G),pure_U_line_dyads=U1,pure_U_reconstructed_W=Wloc,pure_U_span_rank=len(E),pure_U_UV_fits=Wloc is not None,counts=C1,profiles=results,scope='For near-tight exterior rank56, at least one of the source row or target image is unchanged in any 19-term expression. If image unchanged, the five U×V lines either fail to cover the local target or each requires rank4 on the copy/W matrix, giving ≥20. Otherwise row unchanged, and the GL4 of copy space identifies U grade lines by local row span. Exhaust all orbit representatives and test exact actual tensor spans.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
