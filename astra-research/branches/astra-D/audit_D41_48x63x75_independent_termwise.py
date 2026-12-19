"""Independent exact term-and-weight replay, specializing the coordinate D41 witness."""
from pathlib import Path
from itertools import product,permutations
from math import gcd
from fractions import Fraction
import hashlib,gzip,sys,json
from audit_D37_hole_tolerant_materialize import phase_outer
from audit_E45_adaptive_physical_replay import header,rec

def run():
 p=Path('48x63x75_m96743_Q_D41-three-level-outer.txt.gz')
 J=json.loads(Path(p.name.removesuffix('.txt.gz')+'-certificate.json').read_text())
 assert J['outer']['file']=='constructed/section3/2x3x3-r15-hk71-d169dc7.json'
 assert J['partitions']==[[24,24],[23,22,18],[25,25,25]]
 Q=J['outer']['shape'];D=tuple(J['shape']);N=J['rank'];A=phase_outer(J['outer']['file'],Q)
 # Coordinate gauges: permute the middle outer index, no arbitrary matrix algebra.
 off=((0,24),(0,23,45),(0,25,50))
 K0=((24,24),(23,22,18),(25,25,25))
 J0=((0,1),(2,1,0),(0,1,2))
 B=[tuple(tuple((J0[l][a],J0[(l+1)%3][b],int(z))for (a,b),z in U[l].items())for l in range(3))for U in A]
 assert all(z.denominator==1 for U in A for V in U for z in V.values())
 Hp=hashlib.sha256();tot=0;counts=[]
 with gzip.open(p,'rb')as f:
  s=f.readline();Hp.update(s);assert header(s)==(D,N)
  for t,U in enumerate(B):
   K=tuple(min(max(K0[l][a]for a,b,c in U[l]),max(K0[l][b]for a,b,c in U[(l-1)%3]))for l in range(3))
   row=J['terms'][t];assert K==tuple(row['effective_shape'])
   name=Path('D41-pinned-public-leaves')/row['leaf']['output']
   d0=hashlib.sha256();dt=0
   with gzip.open(name,'rb')as g:
    z=g.readline();d0.update(z);L,r=header(z);tgt=next(v for v in permutations(range(3))if tuple(L[i]for i in v)==K)
    assert r==row['active'];M=[]
    # Enumerate physical index injections in source (not reoriented leaf) coordinates.
    for j in range(3):
      k=(j+1)%3;s=tgt[j];h=tgt[k];go=(s+1)%3==h;n=L[h]if go else L[s];S={}
      for a,b,w in U[j]:
        for x,y in product(range(min(K[j],K0[j][a])),range(min(K[k],K0[k][b]))):
          old=x*n+y if go else y*n+x
          goal=(off[j][a]+x)*D[k]+off[k][b]+y
          S.setdefault(old,[]).append((goal,w))
      M.append((s if go else h,S))
    for z in g:
      d0.update(z);dt+=1
      w,V=rec(z);X=[]
      for j,(n,S)in enumerate(M):
       y=sorted((i,w0*w1)for u,w0 in V[n]for i,w1 in S.get(u,()))
       assert y and len({i for i,a in y})==len(y)
       d=gcd(*(a for i,a in y));d=d if y[0][1]>0 else -d
       X.append([(i,a//d)for i,a in y]);w*=d
      Z=f.readline();Hp.update(Z);w0,Y=rec(Z)
      assert w==w0 and Y==X,(t,dt)
    assert dt==r and d0.hexdigest()==row['leaf']['sha256_uncompressed'];tot+=r;counts.append(r)
    print(t,K,r,tot,flush=True)
  assert not f.read()
 assert tot==N and Hp.hexdigest()==J['sha256_uncompressed']
 O=dict(shape=D,active=tot,outer_terms=15,all_normalized_term_weights_and_maps_replayed=tot,sha256_uncompressed=Hp.hexdigest(),per_outer_leaf_counts=counts)
 Path('audit_D41_48x63x75_independent_termwise_result.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run()
