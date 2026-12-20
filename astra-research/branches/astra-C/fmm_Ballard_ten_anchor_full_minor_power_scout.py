"""Finite modular scout: full k-minor power gives saturated residual even when nonconcise."""
from pathlib import Path
import sys
H=Path('fmm_Ballard_ten_duplicate_power_scout.py').read_text();i0=H.index("p=argparse.ArgumentParser()");i1=H.index('def norm(x):');end=H.index("J=json.loads(Path('C-FMM-414")
T0=Path('fmm_Ballard_ten_anchor_scout.py').read_text();k0=T0.index("P=argparse.ArgumentParser()");exec(T0[:k0]+T0[T0.index('F,U=seed()',k0):T0.index('out={}\nfor')]);exec(H[i1:end]);
from itertools import product,combinations_with_replacement
from math import factorial,prod
J=json.loads(Path('C-FMM-546-Ballard-ten-anchor-square-scout.json').read_text());out={}
for ix,rr in J.items():
 if ix in ('149','212','263'):continue
 data=[]
 for z in rr:
  m=z['mode'];d=z['d'];k=z['k'];ids=z['ids'];W=[term[ids,j,:].T[z['coords'][j],:] for j in range(3)];A,B,C=[W[(m+j)%3] for j in range(3)];T=np.einsum('ir,jr,kr->ijk',A,B,C)
  LOW=np.asarray([q['x'] for q in z['samples'] if q['label']=='low'],dtype=np.int64).reshape(-1,d);K=null(LOW);n=K.shape[1]
  if not n:continue
  H=set(norm(K@np.asarray(u,dtype=np.int64)) for u in product(range(-1,2),repeat=n) if any(u));SS=list(combinations(range(A.shape[1]),k));E,_=mon(d,k);B0=cod(B,k,SS);C0=cod(C,k,SS);P0=np.asarray([coeff(A,S,E) for S in SS],dtype=np.int64);G=((B0[:,None,:]*C0[None,:,:]).reshape(-1,len(SS))@P0)%p0;nr=rank(G)
  for l in H:
   v=np.asarray(power(l,E,k),dtype=np.int64)
   if rank(np.vstack((G,v)))>nr:continue
   ng=survived=0;bad=[];drop=[]
   for q in z['samples']:
    x=np.asarray(q['x'],dtype=np.int64)
    if int(np.dot(x,l))%p0==0:continue
    assert q['rank']==k
    M=np.einsum('i,ijk->jk',x,T)%p0;R=null(M);P=null(M.T).T;Q0=T@R%p0;Q1=P@T%p0;n0=len(A);both=np.hstack((Q0.reshape(n0,-1),Q1.reshape(n0,-1)));ind=rref(both.T)[1];r0=len(ind);
    G1=np.vstack((quadrics(Q0[ind]),quadrics(Q1[ind])));I,J0=np.triu_indices(r0);v1=null(G1);K1=np.zeros((v1.shape[1],r0,r0),dtype=np.int64);K1[:,I,J0]=K1[:,J0,I]=v1.T;rk=rank(K1.reshape(-1,r0));ng+=1
    if rk==r0 and v1.shape[1]>=r0:survived+=1;bad.append(dict(x=q['x'],residual_dim=r0,quadrics_nullity=v1.shape[1]));
    if r0<d-1:drop.append([q['x'],r0,rk]);
   ob=dict(ids=ids,mode=m,coords=z['coords'],d=d,k=k,ell=list(map(int,l)),outside=ng,survived=survived,drop=drop,bad=bad);data.append(ob);print(ix,m,ob['ell'],ng,survived,'drops',len(drop),flush=True)
 if data:out[ix]=data
 Path('C-FMM-585-Ballard-ten-anchor-full-minor-power-scout.json').write_text(json.dumps(out,indent=2))
