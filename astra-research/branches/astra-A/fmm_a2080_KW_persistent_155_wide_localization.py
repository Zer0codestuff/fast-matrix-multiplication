"""A2079: actual changed subtotals and exact sign lifts on persistent bridges."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
import argparse,subprocess,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2018_KW25_binary_full_shell import tensor,compact
from fmm_a2063_KW_two_plus_four_packet_circuits import span
from fmm_a2024_KW_recursive_productive_quotient import cut_axes

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--count',type=int,default=10)
 P.add_argument('--seconds',type=int,default=10)
 Q=P.parse_args()
 p,F=next(load());F=list(map(enc,F))
 Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=Z['packets'];M=[{}for _ in range(3)]
 for q,I in enumerate(K):
  for h in range(3):
   for w in span([F[I[i]][h]for i in Z['bases'][q][h][0]]):
    assert w not in M[h];M[h][w]=q
 B=[tensor([F[j]for j in I])for I in K];R=[];V={};seen=set();L=sorted(Path('.').glob('FMM-A2076-KW-persistent-global-bridge-*-r155-mixed*.txt'),key=lambda p:-int(p.stem.split('mixed')[-1]))
 N=0
 for s in L:
  A=list(map(int,s.read_text().split()));E=[A[i:i+3]for i in range(4,len(A),3)]
  D=defaultdict(list);O=[]
  for t in E:
   a,b,c=(M[h].get(t[h],-1)for h in range(3))
   if a>=0 and a==b==c:D[a].append(t)
   else:O.append(t)
  U=[i for i in range(len(K))if B[i]!=tensor(D[i])]
  X=sorted(j for i in U for j in K[i]);S=[F[j]for j in X];T=[*O,*[t for i in U for t in D[i]]]
  W=tensor(S);assert W==tensor(T)and len(T)==len(S)+2
  d=compact(W)[1]
  L0=tuple(sorted(map(tuple,T)))
  if L0 in seen:continue
  seen.add(L0)
  rr=dict(source=s.name,n=len(S),r=len(T),mixed=len(O),shape=d,packets=U,products=X,unrefactored_changed=T);R.append(rr)
  print({k:v for k,v in rr.items()if k!='unrefactored_changed'},flush=True)
  if N>=Q.count:continue
  C=[F[j]for j in range(len(F))if j not in set(X)]+T
  sig=Path(f'FMM-A2080-KW-persistent-bridge-sign-seed-{N}.json')
  with sig.open('x')as file:json.dump(dict(n=[6,6,6],m=155,**{v:[[x[h]>>k&1 for k in range(36)]for x in C]for h,v in enumerate('uvw')}),file,separators=(',',':'))
  name=f'FMM-A2080-KW-persistent-bridge-sign-lift-{N}.json'
  U0=subprocess.run(['../../../.local/env/bin/python','-Bu','fmm_a302_fixed_binary_support_ternary_sign_lift.py',sig,'FMM-A1993-KW-ternary-lift-target.json',name,'--seconds',str(Q.seconds)],check=True,text=True,capture_output=True)
  print(U0.stdout,flush=True)
  S0=json.load(open(name));rr['sign']=S0.get('status');rr['strict']=S0.get('ternary_exact',[])
  N+=1
 with Path('FMM-A2080-KW-persistent-bridge-localization-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
