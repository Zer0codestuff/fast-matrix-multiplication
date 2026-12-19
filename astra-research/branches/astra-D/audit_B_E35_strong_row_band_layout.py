"""Independent exact trace-coordinate, cohorts and deletion/reversal audit of B's E35 band."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as F
import json,gzip,hashlib,time
from sympy import Matrix,eye
D=Path(__file__).parent;B=D.parent/'astra-B';E=D.parent/'astra-E'

def read(p):
 h=hashlib.sha256();O=[]
 with gzip.open(p,'rb')as f:
  z=f.readline();h.update(z);head=z.split();assert head[0]==b'FMMQ1';q=tuple(map(int,head[1:4]));r=int(head[4]);
  for z in f:
   h.update(z);a=list(map(int,z.split()));k=2;T=[]
   for j in range(3):
    n=a[k];V={divmod(a[i],q[(j+1)%3]):a[i+1]for i in range(k+1,k+2*n+1,2)};assert len(V)==n and all(v for v in V.values());T.append(V);k+=1+2*n
   assert k==len(a);O.append((F(a[0],a[1]),T))
 assert len(O)==r
 return q,O,h.hexdigest()

def gen(d):
 L=d-1;D0=d;P={}
 for i in range(d):P[1,i]={i:1,L:1}
 for i in range(1,L):P[4,i]={i:1,L:1,d+i:-1}
 P[4,L]={L:1,**{d+i:1 for i in range(L)},2*d-1:-1};P[4,D0]={2*d-1:1}
 return P

def primitive(v):
 x=v[min(v)];return {k:F(p)/x for k,p in v.items()}

def scan(d,pa):
 Q,T,sha=read(pa);w=2*d;assert Q==(w,w,w+1)
 J=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json').read_text());assert len(J)==len(T)
 P=gen(d);H=defaultdict(list);K=defaultdict(list);other=0
 for k,((tag,idx,slot),(u,U))in enumerate(zip(J,T,strict=True)):
  C=U[2]
  if tag=='column'and (slot,idx[0])in P:
   assert all(i==w for i,j in C);r=primitive({j:z for (i,j),z in C.items()});assert r==primitive(P[slot,idx[0]]),(d,k,tag,idx,slot,r,P[slot,idx[0]])
   H[slot,idx[0]].append(idx[1]);K[slot,idx[0]].append(k)
  elif C and all(i==w for i,j in C):other+=1
 assert len(H)==len(P)==2*d and all(sorted(H[slot,i])==[j for j in range(d+1)if j!=i]for slot,i in H)
 M=Matrix([[P[k].get(j,0)for j in range(w)]for k in sorted(P)]);assert abs(M.det())==1
 return Q,T,sha,dict(d=d,raw_file=pa.name,rank=len(T),row_index=w,sha=sha,cohorts={str(k):K[k]for k in K},cohort_count=len(H),other_native_C_defect_row_factors=other,cohort_determinant=str(M.det()))

def masked(Q,T,cert):
 z=json.loads(cert.read_text());L=Matrix(z['L']);R=Matrix(z['R']);D0=L.inv().T;S0=R.inv();assert L.rows==Q[2] and R.rows==Q[0] and abs(L.det())==abs(R.det())==1
 U={};parts=[];row=z['absent_rows'];cols=z['absent_columns'];Z=set(product(cols,row));sel=set(z['omitted_source_terms'])
 for b,(w,V)in enumerate(T):
  H=defaultdict(F)
  for (k,i),v in V[2].items():
   # Reversed trace C index is (native short i,native long k), transform C'=R^{-1} C L^{-T}.
   for x in range(R.rows):
    s=S0[x,i]
    if not s:continue
    for y in range(L.rows):
     q=D0[k,y]
     if q:H[x,y]+=F(str(s*q))*v
  if not any(v for q,v in H.items()if q not in Z):parts.append(b)
 assert set(parts)==sel and len(T)-len(parts)==z['rank']==z['source_rank']-z['guaranteed_saving']
 return dict(certificate=cert.name,rank=z['rank'],tests=len(T),dropped=len(parts),verified_source_omissions=parts,rank_one_puncture_row=row,rank_one_puncture_columns=cols,det=[str(L.det()),str(R.det())])

if __name__=='__main__':
 t=time.time();PA=B/'14x14x15_m1709_Q_odd_LITA_successive_defect_fill.txt.gz';PB=E/'16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz';O=[]
 for d,p,ss in [(7,PA,(0,7)),(8,PB,(0,))]:
  Q,T,h,R=scan(d,p);D0=[]
  for i in ss:
   f=next(B.glob(f'{2*d+1}x{2*d}x{2*d}_m*_Q_B-strong-row-band-hole-{2*d}-{i}-{d}-certificate.json'));D0.append(masked(Q,T,f))
  R['mask_controls']=D0;O.append(R);print({k:v if k!='mask_controls'else[(x['rank'],x['dropped'])for x in v]for k,v in R.items()if k!='cohorts'},flush=True)
 (D/'audit_B_E35_strong_row_band_layout_result.json').write_text(json.dumps(dict(cases=O,uniform_determinant='upper d basis; project to lower block, eliminate unit ±e[d+i] (1<=i<L), then surviving lower vectors +e[2d−1] and +e[d] modulo that give signed identity; determinant ±1 for all d',scope='independent native trace and all cohort raw coefficients; all exact support deletions after axis reversal/puncture, not duplicate global Brent; same ordinary E35 prerequisite families',seconds=time.time()-t),indent=2)+'\n')
