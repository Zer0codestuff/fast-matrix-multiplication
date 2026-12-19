"""Insert the new rank15 local escape into actual 7×7×9 rank313 binary coefficients."""
from pathlib import Path
from itertools import product
import argparse,json,hashlib
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def main():
 p=argparse.ArgumentParser();p.add_argument('core',type=Path);p.add_argument('escape',type=Path);p.add_argument('base',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.core.read_bytes());T=[tuple(t)for t in json.loads(a.escape.read_bytes())['witness']['scheme']];orig=[tuple(t)for t in next(iter(read(a.base)))];dims=(49,63,63);F=coeff(orig,*dims);Q=[];used=set()
 for i,c in enumerate(d['cores']):
  idx=c['slots'];cols=c['lift_columns'];assert not used&set(idx);used.update(idx)
  def cv(z):return tuple(xor(cols[k][p]for p in pos(z[k]))for k in (2,1,0))
  before=[orig[j]for j in idx];canonical=[cv(z)for z in c['canonical_slots']];after=[cv(z)for z in T];assert coeff(before,*dims)==coeff(canonical,*dims)==coeff(after,*dims);Q.append(dict(ids=idx,terms=after,changed=15-len(set(before)&set(after))));
 R=[]
 for m in (1,2,4,8,3,5,9,15):
  X=orig.copy();n=[]
  for i,q in enumerate(Q):
   if m>>i&1:
    n.append(i)
    for j,z in zip(q['ids'],q['terms']):X[j]=z
  assert coeff(X,*dims)==F and len(X)==313;f=a.out.with_name(a.out.stem+f'-BINARY-mask{m:02x}.json');
  with f.open('x')as fp:json.dump(dict(n=[7,7,9],m=313,**{c:[[zz[i]>>k&1 for k in range(dims[i])]for zz in X]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  R.append(dict(mask=m,blocks=n,changed_positions=sum(x!=y for x,y in zip(X,orig)),changed_up_to_permutation=313-len(set(X)&set(orig)),path=str(f),sha256=hashlib.sha256(f.read_bytes()).hexdigest()));
 print([(x['mask'],x['changed_up_to_permutation'])for x in R],flush=True)
 with a.out.open('x')as fp:json.dump(dict(core=str(a.core),escape=str(a.escape),source=str(a.base),outputs=R,scope='Four actual binary local lifts checked against original rank313 subpackets before substituting. Every output expands the complete original 49×63×63 tensor; signs not addressed here.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
