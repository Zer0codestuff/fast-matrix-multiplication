"""Full integer bilinear replay of compiled signed-addition circuit tapes."""
import json,sys,hashlib
from itertools import product
from pathlib import Path
from F175_r45_independent_receiver_atlas import p

def apply(T,values):
  assert len(values)==T['source_inputs'] and not T['transposed']
  F=list(values)
  for a,b,w in T['helpers']:F.append(F[a]+w*F[b])
  R=[sum(F[g]*z for g,z in U)for U in T['final']]
  out=[R[j]*w for j,w in T['aliases']]
  ops=len(T['helpers'])+sum(len(W)-1 for W in T['final'])
  assert ops==T['direction_verified_adds']
  return out

def run(name):
   J=json.loads(Path(name).read_text());Z=[]
   for U in J:
      a,b,c=U['format'];r=U['products'];T=U['steps']
      assert all(not x['transposed']for x in T),'need actual transposition constructor if chosen'
      preA=[apply(T[0],[int(i==j)for j in range(a*b)])for i in range(a*b)]
      preB=[apply(T[1],[int(i==j)for j in range(b*c)])for i in range(b*c)]
      H=hashlib.sha256();checked=0;products=0
      for i,j in product(range(a*b),range(b*c)):
         P=[x*y for x,y in zip(preA[i],preB[j],strict=True)];assert len(P)==r
         Y=apply(T[2],P);want=[0]*(a*c)
         u,v=divmod(i,b);w,z=divmod(j,c)
         if v==w:want[z*a+u]=1
         assert Y==want,(i,j,Y,want)
         checked+=len(Y);products+=r
         H.update((' '.join(map(str,Y))+'\n').encode())
      L=[x['direction_verified_adds']for x in T]
      K=dict(source=U['source'],shape=U['format'],products=r,signed_add_sub=sum(L),scalings=0,per_leg=L,all_integer_brent=checked,exact_basis_pair_replays=(a*b)*(b*c),logical_product_evaluations=products,replay_output_SHA=H.hexdigest())
      assert sum(L)==U['verified_additions'];Z.append(K);print(K,flush=True)
   (p/'F219-R63-EXACT-ENTIRE-ARITHMETIC-TAPE-REPLAY.json').write_text(json.dumps(dict(records=Z,tapes=Path(name).name,scope='Integer circuit execution on all elementary input pairs; verifies full bilinear coefficient tensor. Signed aliases free, nonunit scales count zero. No general arithmetic optimality claim.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1])
