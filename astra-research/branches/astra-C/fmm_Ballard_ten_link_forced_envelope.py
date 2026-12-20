"""Independent exact composition of pinned substitution charts and later Koszul certificates."""
from pathlib import Path
from sympy import Matrix, Rational
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json
p=argparse.ArgumentParser();p.add_argument('--first',required=True);p.add_argument('--first-audit',required=True);p.add_argument('--second-audit',required=True);p.add_argument('--out',required=True);a=p.parse_args()
read=lambda f:json.loads(Path(f).read_text());first,fa,sa=read(a.first),read(a.first_audit),read(a.second_audit)
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
out={}
for ix,rr in sa.items():
 q=next((z for z in rr if z.get('proof')),None)
 if q is None:continue
 f=next(z for z in first[ix] if 'forced_value'in z)
 f0=next(z for z in fa if int(ix)==z['case'])
 assert q['ids']==f['ids']==f0['ids'] and f0['proved']=='forced_only'
 K,V=f['chart'],f['kept'];Z=Matrix([Rational(v) for v in f['forced_value']]).reshape(len(V),len(K));r=len(f['ids'])-1-len(K);assert q['goal']==r
 m=f['mode'];delta=(q['mode']-m)%3;B=[Matrix(z) for z in f['basis']];R=[]
 for j in range(3):
  S=Matrix([terms[t][(m+j)%3] for t in f['ids']]).T
  J=list(B[j].T.rref()[1]);W=B[j][J,:].inv()*S[J,:];assert B[j]*W==S
  if j==0:W=W[V,:]-Z*W[K,:]
  R.append(W)
  # Desired columns must be the same linear projection of the forced quotient
  P=Matrix(q['projectors'][(j-delta)%3]);D=P*S
  assert len(W.col_join(D).rref()[1])==len(W.rref()[1]),(ix,j)
 assert all(len(c)==9 and c==list(range(9)) for c in q['coords'])
 out[ix]={'ids':f['ids'],'first_mode':m,'first_chart':K,'forced_value':f['forced_value'],'first_steps':f0['initial_steps'],'first_threshold':f0['threshold'],'quotient_hypothetical_rank':r,'second_mode':q['mode'],'second_dims':q['dims'],'second_p':q['p'],'second_rank':q['rank'],'second_threshold':q['target'],'exact_rank':10};print(ix,out[ix],flush=True)
Path(a.out).write_text(json.dumps(out,indent=2))
