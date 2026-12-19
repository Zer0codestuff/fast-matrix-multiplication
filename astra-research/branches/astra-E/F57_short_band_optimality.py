"""Certify best one-row B strip deletion within arbitrary separable GL row/column alignment (if modular upper matches Q)."""
from pathlib import Path
from collections import defaultdict, Counter
from flint import fmpq_mat
from time import time
import json,sys,subprocess
from F04_materialize_grouped_outer import from_file
from F51_short_square_band_rays_fast import rank1
p=Path(__file__).parent

def run():
 t0=time();p0=p.parents[2]/'.local/odd2/22x22x23_m5413_Q.txt.gz';q=(23,22,22);D,A=from_file(p0,q);S=defaultdict(lambda:defaultdict(list));
 for i,(w,U) in enumerate(A):
   z=rank1(U[1],22)
   if z:r,c=z;S[r][c].append(i)
 Q=json.loads((p/'F51-E35-SHORT-SQUARE-BAND-RAYS-FAST.json').read_text());data=[];V=[]
 for cap in (20,10):
   best=len(Q['best'][str(cap)]['drop_indices']);
   for r,C in S.items():
      m=sum(map(len,C.values()));
      if m<=best:continue
      R=sorted(C,key=lambda x:-len(C[x]));H,d=fmpq_mat(R).rref();pi=[next(j for j in range(22)if H[i,j])for i in range(d)];
      if m-max(0,d-cap)<=best:continue
      k='\n'.join([f'{d} {len(C)} {cap} {best} 5000',*(' '.join(map(str,(len(C[x]),*(x[i]for i in pi))))for x in R)]);data.append(k);V.append((cap,best,r,C,R,d))
 out=subprocess.check_output([p/'F57_modular_band_packing_certificate.run'],input=f'{len(V)}\n'+'\n'.join(data)+'\n',text=True);J=[]
 for y in out.splitlines():
   i,r,b0,n0,m,stop=map(int,y.split());cap,best,row,S,Q,d=V[i];assert r==d;ids=[j for j in range(len(Q))if m>>j&1];U=[Q[j]for j in ids];err=fmpq_mat(U).rank() if U else 0;cnt=sum(len(S[V])for V in U);assert not m or cnt==b0
   J.append(dict(original_strip=cap,row_ray=row,columns=len(Q),total=sum(map(len,S.values())),col_rank=d,current_Q=best,best_Fp=b0,nodes=n0,timed_out=bool(stop),candidate_Q_rank=err,candidate_columns=U,drop_indices=sorted(i for x in U for i in S[x])));
   print({k:v for k,v in J[-1].items()if k not in ('row_ray','candidate_columns','drop_indices')},flush=True)
 (p/'F57-SHORT-BAND-EXACT-PACKING-OPTIMALITY.json').write_text(json.dumps(dict(source=str(p0),ring='Q',prime=65521,scope='upper from exact finite-field weighted span packing on every eligible row ray; Q spans remain feasible mod p, while selected Q lower verified directly',lower={i:len(z['drop_indices'])for i,z in json.loads((p/'F51-E35-SHORT-SQUARE-BAND-RAYS-FAST.json').read_text())['best'].items()},cases=J,sec=time()-t0),indent=2)+'\n')
if __name__=='__main__':run()
