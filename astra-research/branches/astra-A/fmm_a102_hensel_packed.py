"""Audit quadratic residue lifting by direct packed-trit enumeration; no conditional elimination."""
from fmm_a99_hensel_quadratic import *
import subprocess
def main():
  import sys
  src,pr,wit,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  A=np.asarray(A,dtype=np.int64)
  F,info=equations(R,A);info['terms']=len(R)
  assert F is not None
  f=info.pop('f');info.pop('solution_for')
  G,z,E,L=reduce_linear(F);assert G is not None and G[1].shape[1]==16
  info['linear_elimination']=L
  c,B,Q=G;h=B.shape[1];r=B.shape[0]
  K=np.concatenate([c[None],B.T,Q[:,np.triu_indices(h)[0],np.triu_indices(h)[1]].T])
  txt=' '.join(map(str,[h,r,h//2,*K.flatten().tolist()]))+'\n'
  RZ=subprocess.run(['./tmp/a102_hensel'],input=txt,text=True,capture_output=True,check=True)
  *X,Y=RZ.stdout.splitlines();total,sat=map(int,Y.split()[1:]);assert total==3**h and len(X)<=sat
  info['checked_direct']=total;info['total_mod27_compatible_classes']=sat;info['mod27_compatible_samples']=[]
  for w in X:
      u=np.asarray(list(map(int,w)),dtype=np.int64);zz=(z+E@u)%3
      assert not np.any(f(zz));info['mod27_compatible_samples'].append(zz.tolist())
  info['all_mod9_lifts_fail_mod27']=not sat
  with out.open('x') as q:json.dump(info,q,indent=2);q.write('\n')
  print(info,flush=True)
if __name__=='__main__':main()
