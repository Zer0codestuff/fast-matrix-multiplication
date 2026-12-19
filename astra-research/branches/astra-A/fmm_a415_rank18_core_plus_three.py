"""Explicit 6×6 matrix units plus three removable rank-one slices in the last quotient."""
from pathlib import Path
import argparse,json,hashlib
from fmm_a414_Vquot_matrix_algebra_structure import span,cols,rows,basis,xor
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,read,add,in_span
from fmm_a308_packet19_quotient_rankone_dictionary import basis as old_basis,red as old_red

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('packet',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=list(map(int,Path(Z['source']).read_text().split()));m,n,r,k=T[:4];S=T[4:];assert (m,n,r,k)==(7,8,12,0)
 Q=[q for q in Z['max_core_cases']if q['slice_count']==512 and q['intersection_with_zero']==1 and q['algebra_closed']];assert len(Q)==1;Q=Q[0];U=Q['ucols'];W=Q['wrows'];B=[int(x,16)for x in Q['ambient_slice_basis']];O=[int(x,16)for x in Z['all_rankone_basis']];assert len(basis(B+O))==r and len(basis(S+B+O))==r
 Ur={v:i for i,v in enumerate(span(U))};Wr={v:i for i,v in enumerate(span(W))};
 def coord(x):
  X=[Ur[y]for y in cols(x,m,n)];r0=[sum(((X[j]>>i)&1)<<j for j in range(n))for i in range(6)];
  return sum(Wr[y]<<(i*6)for i,y in enumerate(r0))
 def mv(x,v):return sum(((y&v).bit_count()%2)<<j for j,y in enumerate(rows(x,6,6)))
 def matrix(B):return sum(v<<(6*j)for j,v in enumerate(transcols(B)))
 def transcols(B):return [sum(((v>>i)&1)<<j for j,v in enumerate(B))for i in range(6)]
 def mul(x,y):return matrix([mv(x,v)for v in cols(y,6,6)])
 c=coord(int(Q['identity_matrix_slice'],16));assert c==int(Q['six_dyad_matrix'],16);M={mv(c,v):v for v in range(64)};assert len(M)==64;inv=matrix([M[1<<i]for i in range(6)]);G=set(mul(coord(x),inv) for x in span(B));assert len(G)==512
 e=[int(x,16)for x in Q['ortho_idempotents']];I=sum(1<<(7*i)for i in range(6));assert len(e)==3 and xor(e)==I and all(mul(x,y)==(x if i==j else 0)for i,x in enumerate(e)for j,y in enumerate(e));
 f={}
 for i in range(3):
  for j in range(3):
   H={mul(mul(e[i],x),e[j]) for x in G};assert len(H)==2;H.remove(0);f[i,j]=H.pop()
 assert all(mul(f[i,j],f[k,l])==(f[i,l]if j==k else 0)for i,j in f for k,l in f)
 P0=basis(cols(e[0],6,6));assert len(P0)==2;X=[mv(f[i,0],v)for i in range(3)for v in P0];Y=matrix(X);assert len(basis(X))==6
 # Verify every matrix unit on every coordinate vector, not just ranks and the algebra table.
 for i,j in f:
  for k in range(3):
   for l in range(2):assert mv(f[i,j],X[2*k+l])==(X[2*i+l]if k==j else 0)
 from itertools import combinations
 R=[(x,basis(cols(x,m,n))[0],basis(rows(x,m,n))[0])for x in span(O)if len(basis(cols(x,m,n)))==1]
 route=None
 for rec in combinations(R,3):
  if len(basis(x for x,u,v in rec))!=3:continue
  for i,(x,u,v)in enumerate(rec):
   W0=[v0 for j,(x0,u0,v0)in enumerate(rec)if j!=i]
   if u not in Ur and len(basis(W0+W))==len(W)+2:route=(rec,u,W0);break
  if route:break
 assert route is not None
 rec,kill_u,kill_w=route;H=[(u,v)for x,u,v in rec];assert all(x==sum(v<<(i*n)for i in pos(u))for x,u,v in rec)
 source=json.loads(a.packet.read_bytes());N=next(iter(read(Path(source['source']))));p0=source['packet'];J=[297,300,302,310];W0=old_basis(N[i][2]for i in p0);QV=[(N[i][1],old_red(W0,N[i][2]))for i in J];D={};relations=[]
 for i,(v,w) in enumerate(QV):
  y=sum(w<<(j*63)for j in pos(v));h=add(D,y,1<<i)
  if h is not None:relations.append(h)
 assert len(D)==3 and relations==[15]
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),packet=str(a.packet),source_sha=hashlib.sha256(a.source.read_bytes()).hexdigest(),core_U=U,core_W=W,core_dim=9,core_matrix_units={f'{i},{j}':hex(v)for (i,j),v in f.items()},core_basis_change=X,nine_units_verified=True,extra_rankone=[dict(u=u,w=w)for u,w in H],fixed_kill_direction_u=kill_u,fixed_kill_direction_w=kill_w,projected_packet_rank=18,core_rank_reference='https://doi.org/10.1515/dma-2026-0015',crosscheck_core_rank_reference='https://arxiv.org/abs/2609.14393v3',last_helper_outside_W_pair_relations=relations,quadruple=J,scope='The V-quotient slice space splits as a multiplicity-two full 3×3 matrix algebra (rank 15 by the cited theorem) and a 3D span of rank-one matrices. Projection along three actual V-external factors, followed by fixed U,W maps that kill the displayed extras, proves rank at least 18; the known 15-term core plus the 3 extras gives equality. Consequently a subsequent projected 18-term decomposition is rank-minimal, forcing zero outside-W tensor, and the sole outside-W pair relation is 1111 so all four U shifts must be identical.'),fp,indent=2);fp.write('\n')
 print(dict(quotient_rank=18,core_units=len(f),extra_slices=len(O),outside_W_kernel=relations),flush=True)
if __name__=='__main__':main()
