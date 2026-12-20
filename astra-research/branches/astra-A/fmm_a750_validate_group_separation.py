"""Independent physical validation and exact rational lift for all four hard common-group separators."""
import json,glob
from pathlib import Path
src=Path('fmm_a716_one_anchor_cover_independent.py').read_text().split('out=[]')[0]
exec(src)
src=Path('fmm_a711_rational_certificate_of_separable_retractions.py').read_text()
i=src.index('def rational_projection(');j=src.index('out=[]',i)
from flint import fmpq_mat
def vecsum(L,n):return [sum(z) for z in zip(*L)]if L else [0]*n
def apply(X,v):return vecsum([[x*a for a in b]for x,b in zip(v,X)if x],len(X[0]))
exec(src[i:j])
L=[]
for name in sorted(glob.glob('FMM-A730-full-group-retraction-axis*-members*-slack0-seed2.json')):
 F=json.load(open(name));assert F['status']=='satisfiable'
 ax=F['axis'];H=F['members'];K=[i for i in range(3)if i!=ax];V=F['witness'];I=set(range(313))-set(H);S=[];DD=[]
 for k,R in zip(K,V['retractions']):
  W=[O['uvw'[k]][j]for j in H];g,X=linear_retraction(W,{i:bit(x)for i,x in R.items()})
  valid={j for j in I if g(bit(O['uvw'[k]][j]))==0};S.append(valid)
  r,t,X0=rational_projection([O['uvw'[k]][i]for i in valid],W)
  DD.append(dict(axis=k,binary_projection=X,binary_kills=sorted(valid),rational_killed_rank=r,rational_preserved_helper_rank=t,
    rational_projection=[[str(x)for x in q]for q in X0]if X0 else None))
 assert S[0]|S[1]==I
 print(ax,H,'binary all',len(I),'rational',all(q['rational_projection']for q in DD),[(q['rational_killed_rank'],q['rational_preserved_helper_rank'])for q in DD],flush=True)
 L.append(dict(axis=ax,helpers=H,modal_retractions=DD,rational_ok=all(q['rational_projection']for q in DD)))
with open('FMM-A750-independent-common-group-separation.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
