"""Exact scalar-extension split of the 18-slot shared hard component."""
from pathlib import Path
import argparse,json,hashlib
from fmm_a414_Vquot_matrix_algebra_structure import span,cols,rows,basis,xor

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=list(map(int,Path(Z['source']).read_text().split()));m,n,r,k=T[:4];S=T[4:];assert (m,n,r,k)==(6,8,12,0)
 Q=[q for q in Z['max_core_cases']if q['slice_count']==512 and q['intersection_with_zero']==1 and q['algebra_closed']];assert len(Q)==1;Q=Q[0];U=Q['ucols'];W=Q['wrows'];B=[int(x,16)for x in Q['ambient_slice_basis']];O=[int(x,16)for x in Z['all_rankone_basis']];assert len(basis(B+O))==r and len(basis(S+B+O))==r
 Ur={v:i for i,v in enumerate(span(U))};Wr={v:i for i,v in enumerate(span(W))};
 def coord(x):
  X=[Ur[y]for y in cols(x,m,n)];r0=[sum(((X[j]>>i)&1)<<j for j in range(n))for i in range(6)];
  return sum(Wr[y]<<(i*6)for i,y in enumerate(r0))
 def mv(x,v):return sum(((y&v).bit_count()%2)<<j for j,y in enumerate(rows(x,6,6)))
 def matrix(B):return sum(sum(((v>>i)&1)<<j for j,v in enumerate(B))<<(6*i)for i in range(6))
 def mul(x,y):return matrix([mv(x,v)for v in cols(y,6,6)])
 c=coord(int(Q['identity_matrix_slice'],16));assert c==int(Q['six_dyad_matrix'],16);M={mv(c,v):v for v in range(64)};assert len(M)==64;inv=matrix([M[1<<i]for i in range(6)]);G=set(mul(coord(x),inv) for x in span(B));assert len(G)==512
 e=[int(x,16)for x in Q['ortho_idempotents']];I=sum(1<<(7*i)for i in range(6));assert len(e)==3 and xor(e)==I and all(mul(x,y)==(x if i==j else 0)for i,x in enumerate(e)for j,y in enumerate(e));
 f={}
 for i in range(3):
  for j in range(3):
   H={mul(mul(e[i],x),e[j]) for x in G};assert len(H)==2;H.remove(0);f[i,j]=H.pop()
 assert all(mul(f[i,j],f[k,l])==(f[i,l]if j==k else 0)for i,j in f for k,l in f)
 H=[(basis(cols(x,m,n))[0],basis(rows(x,m,n))[0])for x in O];assert all(x==sum(v<<(i*n)for i in range(m)if u>>i&1)for x,(u,v)in zip(O,H));W0=basis(v for u,v in H);assert len(W0)==2 and len(basis(list(W0)+W))==8
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),sha256=hashlib.sha256(a.source.read_bytes()).hexdigest(),M3_multiplicity2_verified=all(mul(f[i,j],f[k,l])==(f[i,l]if j==k else 0)for i,j in f for k,l in f),rank15_reference='https://doi.org/10.1515/dma-2026-0015',core_W_basis=W,extra_W_basis=W0,extra_rankone=[dict(u=u,w=w)for u,w in H],full_rank=18,scope='The 18-term component has a slice basis consisting of the rank-15 <3,2,3> core and three independent scalar slices. Their W support is a two-dimensional complement to the six-dimensional core. Delete three actual outside-V factors and then project W onto core along this complement, which kills all modified scalar slices independently of how V was projected. Gives rank at least 18, original construction attains.'),fp,indent=2);fp.write('\n')
 print(dict(core_rank=15,extra=3,component_rank=18,W_complement=W0),flush=True)
if __name__=='__main__':main()
