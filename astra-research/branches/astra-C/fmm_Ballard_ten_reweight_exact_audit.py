"""Verify modulo-p rank certificate for absence of nontrivial scalar reweights in the fixed supports."""
from pathlib import Path
from flint import fmpz_mat
import hashlib,sys
H=Path('fmm_Ballard_ten_reweight_surgery.py').read_text();p=H.index("P=argparse.ArgumentParser()");h=H[:p]+H[H.index('F,U=seed()',p):H.index('out=[];')];exec(h)
J=json.loads(Path('C-FMM-414-Ballard-ten-koszul-survivors.json').read_text())['survivors'];cases=[(i,q['ids']) for i,q in enumerate(J)];seen={tuple(q) for _,q in cases};
for i in range(400):
 q=sorted(rng.sample(range(23),10))
 if tuple(q) not in seen:seen.add(tuple(q));cases.append((306+i,q))
H={};r=[]
for i,ids in cases:
 M=[term[ids,j,:] for j in range(3)];d=[fmpz_mat(V.tolist()).rank() for V in M];assert d==[rank(V) for V in M]
 for ax in ((0,1,2),(0,1),(0,2),(1,2)):
  G,Z,I,d0=system(ids,ax);assert d0==d and rank(G[:,I])==len(I)
  hidden=sorted(set(range(len(Z)))-set(map(int,I)))
  for j in hidden:
   for m in ax:assert fmpz_mat(np.vstack((M[m],term[Z[j],m,:])).tolist()).rank()==d[m]
  z=H.setdefault(str(ax),[0,0]);z[0]+=1;z[1]+=len(hidden)
  if len(ax)==3:r.append([i,ids,d,[Z[j] for j in hidden]])
print(H,hashlib.sha256(json.dumps(r).encode()).hexdigest());Path('C-FMM-556-Ballard-ten-reweight-exact-audit.json').write_text(json.dumps({'p':p0,'statistics':H,'supports':r},indent=2))
