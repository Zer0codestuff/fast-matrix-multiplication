#!/usr/bin/env python3
"""Exact Phi/Psi and Haar-rate invariants for the public DPS and rank-seven orbit witnesses."""
from fractions import Fraction as Q
from pathlib import Path
import json
# Load only the exact witness definitions, not the earlier script's report-writing main code.
_ref = Path(__file__).with_name('audit_D786_strassen_sharp_schatten.py').read_text()
_witness = {}
exec(compile(_ref.split('def rank1_int(',1)[0], 'D786-pinned-witness-definitions','exec'),_witness)
bank,sqF,mm,entries,transform,P=(_witness[x] for x in ('bank','sqF','mm','entries','transform','P'))
equi=transform(bank,(P,P,P));_witness['brent'](equi)
for i in range(3):
 cycle=[t[i:]+t[:i]for t in equi]
 assert sum(sqF(mm(a,b))*sqF(c)for a,b,c in cycle)==Q(44,3)
from verify_D823_DPS48_stochastic_rounding_variance import load

def real(q):
 if isinstance(q,Q)or isinstance(q,int):return Q(q)
 assert q.b==0;return q.a

def invariants(t):
 phi=sum(sqF(a)*sqF(b)*sqF(c)for a,b,c in t)
 psi=sum(sqF(mm(a,b))*sqF(c)for a,b,c in t)
 return real(phi),real(psi)

def coeff(a,b,c,phi,psi):
 if b==1:return (phi/Q(a*c),Q(0),phi/Q(a*c))
 D=Q((b-1)*(b+2),2)
 L=phi/Q(a*c*b*b);delta=(psi-phi/b)/(a*c*D)
 return (L,delta,L+delta*(1-Q(1,b)if delta>=0 else -Q(1,b)))

def reshape(t,n):return [list(t[i:i+n])for i in range(0,len(t),n)]

q={}
for name,t,n in [('strassen_classical',bank,2),('strassen_balanced',equi,2),('DPS48_public',[(reshape(a,4),reshape(b,4),reshape(c,4))for a,b,c in load()],4)]:
 phi,psi=invariants(t);L,d,f=coeff(n,n,n,phi,psi)
 q[name]={'Phi':str(phi),'Psi':str(psi),'Lambda':str(L),'Delta':str(d),'Haar_f':str(f)}
assert q['strassen_balanced']=={'Phi':'200/9','Psi':'44/3','Lambda':'25/18','Delta':'4/9','Haar_f':'29/18'}
assert q['DPS48_public']=={'Phi':'512','Psi':'192','Lambda':'2','Delta':'4/9','Haar_f':'7/3'}
# At the balanced rank-one digits, AB has the expected two outer image rays.
weights=[real(sqF(mm(a,b))*sqF(c))for a,b,c in equi]
assert weights==[Q(4)]+[Q(16,9)]*6
# All normalized outer projector moments coincide for the product factor and C.
def matadd(z,x):return [[a+b for a,b in zip(u,v)]for u,v in zip(z,x)]
def transpose(x):return list(zip(*x))
for which in [0,1]:
 s=[[0,0],[0,0]];v=[[0,0],[0,0]]
 for a,b,c in equi[1:]:
  ab=mm(a,b)
  if which==0:
   x=mm(ab,transpose(ab));y=mm(transpose(c),c)
  else:
   x=mm(transpose(ab),ab);y=mm(c,transpose(c))
  s=matadd(s,[[z/sqF(ab)for z in r]for r in x]);v=matadd(v,[[z/sqF(c)for z in r]for r in y])
 assert s==v==[[3,0],[0,3]]
for k in range(1,9):
 n=2**k;phi=Q(200,9)**k;psi=Q(44,3)**k;L,d,f=coeff(n,n,n,phi,psi)
 assert d>0
 q[f'equilateral_kronecker_{k}']={'Phi':str(phi),'Psi':str(psi),'Haar_f':str(f),'size':n}
assert q['equilateral_kronecker_2']['Haar_f']=='2339/972'
assert Q(q['equilateral_kronecker_2']['Haar_f'])>Q(q['DPS48_public']['Haar_f'])
Path('verify-D846-haar-minimax-invariants.json').write_text(json.dumps(q,indent=2)+'\n')
print(json.dumps({k:v for k,v in q.items()if k in ('strassen_classical','strassen_balanced','DPS48_public','equilateral_kronecker_2')}))
