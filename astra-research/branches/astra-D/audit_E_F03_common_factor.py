"""Independent exact audit of E F03's Perminov-46 grouping and strongest implemented ungrouped closure."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from sys import argv
from fractions import Fraction
import json,re,hashlib,time,subprocess
D=Path(__file__).resolve().parent;E=D.parent/'astra-E';B=D.parent/'astra-B';N=96
F='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json';Q=(2,4,7)
REF=D.parents[2]/'.local/ref/renew';TARGETS=[(28,49,56),(44,77,88),(50,84,96)]
def terms(u,var):
 u=u.replace(' ','');pattern=rf'([+-]?)([0-9]*)({var}[0-9]+)';L=re.findall(pattern,u);assert ''.join(''.join(z)for z in L)==u,(var,u,L)
 V=defaultdict(int)
 for sig,v,k in L:V[k]+=(-1 if sig=='-'else 1)*int(v or '1')
 return {k:v for k,v in V.items() if v}
def extract(file=F,dims=Q):
 Q=dims
 J=next(z for z in json.loads((REF/'solven.json').read_text())['schemes']if z.get('file')==file)
 T=[]
 xyz=lambda L:{(int(k[-2])-1,int(k[-1])-1):v for k,v in L.items()}
 for t,s in enumerate(J['multiplications']):
  m,a,b=re.fullmatch(r'm(\d+)\s*=\s*\(([^()]*)\)\s*\*\s*\(([^()]*)\)',s).groups();assert int(m)==t+1
  T.append([xyz(terms(a,'a')),xyz(terms(b,'b')),{}])
 for b in J['elements']:
  m,u=b.replace(' ','').split('=');i,j=(int(k)-1 for k in m[1:]);assert i<Q[0] and j<Q[2]
  for p,v in terms(u,'m').items():T[int(p[1:])-1][2][j,i]=v
 assert len(T)==J['rank']
 C=defaultdict(int)
 for L in T:
  for (a,x),(b,y),(c,z)in product(*(W.items()for W in L)):C[a,b,c]+=x*y*z
 want={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,Q))};assert {k:v for k,v in C.items()if v}==want
 return T,hashlib.sha256(json.dumps([J['multiplications'],J['elements']],separators=(',',':')).encode()).hexdigest()
def profile(T,P):
 return [tuple(min(max(P[j][a]for a,b in u[j]),max(P[j][b]for a,b in u[(j-1)%3]))for j in range(3))for u in T]
def read():
 S=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text());T,s=extract();rows=[];cases=[]
 def norm(W):
  a=W[min(W)];return tuple(sorted((k,Fraction(v,a))for k,v in W.items())),a
 A=defaultdict(list)
 for j,U in enumerate(T):A[norm(U[0])[0]].append(j)
 assert len(A)==23 and all(len(g)==2 for g in A.values())
 for k in TARGETS:
  W=next(z for z in S['wins']if tuple(sorted(z['dims']))==k and S['sources'][z['outer_id']]['file']==F and len(z['groups'])==23)
  H=W['dims'];P=[[n//q+int(j<n%q)for j in range(q)]for n,q in zip(H,Q)];R=profile(T,P);uses=set();records=[]
  for j,g,K,r in W['groups']:
   assert j==0 and len(g)==2 and not uses.intersection(g);uses.update(g)
   u,v=g;U=[T[l]for l in g];L=[norm(Z[0])for Z in U]
   assert L[0][0]==L[1][0]
   q1,q2=(R[l]for l in g);assert K==[max(q1[0],q2[0]),max(q1[1],q2[1]),q1[2]+q2[2]]
   # Independent exact coefficient replay of the small raw outer group and its concatenate/split product.
   # One-channel independent slots test raw scalar coefficients; wide/ragged proof in note.
   D0=defaultdict(int);D1=defaultdict(int);S0=dict(L[0][0]);off=[0,Q[2]]
   for h,(a,b,c) in enumerate(U):
    B0={(i,j+off[h]):L[h][1]*y for (i,j),y in b.items()};C0={(i+off[h],j):z for (i,j),z in c.items()}
    for (q,x),(r0,y),(r1,z) in product(a.items(),b.items(),c.items()):D0[q,r0,r1]+=x*y*z
    # Per concatenated output column channel, C reads only that channel, so no cross terms.
    for (q,x),((i,c1),y),((c2,h0),z) in product(S0.items(),B0.items(),C0.items()):
       if c1//Q[2]==c2//Q[2]:D1[q,(i,c1%Q[2]),(c2%Q[2],h0)]+=x*y*z
   assert {k:v for k,v in D0.items()if v}=={k:v for k,v in D1.items()if v}
   records.append(dict(term_ids=g,leaf_dims=K,rawwidths=[q1,q2],planned_rank=r,ratio=str(Fraction(L[1][1],L[0][1])),nonzero_local_coeffs=sum(bool(v)for v in D0.values())))
  assert uses==set(range(46));assert sum(z['planned_rank']for z in records)==W['rank']
  cases.append(dict(shape=k,orientation=H,pilot_closed=W['prev'],group_rank=W['rank'],pilot_sum=W['sum'],partitions=P,groups=records))
 return dict(source=F,formula_sha256=s,exact_outer_coefficients=(prodq:=Q[0]*Q[1]*Q[2])**2,nonzero_outer=prodq,cases=cases)
def closure(A):
 S=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items())
 Z=subprocess.check_output([str(D/'audit_E_close.run'),str(N),'pad','allranks'],input=S,text=True)
 return {tuple(u[:3]):u[3]for u in json.loads(Z)}
def baseline(O):
 G=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
 A=dict(zip(G,map(int,(E/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split()),strict=True))
 def add(k,r):
    k=tuple(sorted(k));A[k]=min(A[k],r)
 keys=('E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json')
 for nm in keys:
    for W in json.loads((E/nm).read_text())['winners']:
       h,r=(W['shape'],W['gauged'])if isinstance(W,dict)else(W[:3],W[4]);add(h,r)
 for d in range(5,48):
    R=(8*d**3+54*d*d+76*d+9)//3
    for k in range(1,d-3):add((2*d-k,2*d+1,2*d+1),R-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3)
 O['pilot_repro']=[A[q]for q in TARGETS];assert O['pilot_repro']==[z['pilot_closed']for z in O['cases']]
 for p in (D.glob('audit_D41_retarget_*_result.json')):
    keys+=('D/'+p.name,)
    for W in json.loads(p.read_text())['winners']:add(W['shape'],W['new'])
 p=D/'audit_D43_exact_axis_budget_search_result.json';keys+=('D/'+p.name,)
 for W in json.loads(p.read_text()):add(W['shape'],W['best']['final'])
 p=D/'audit_D51_integer_multilevel_retarget_cap48_result.json';keys+=('D/'+p.name,)
 for W in json.loads(p.read_text())['improvements']:add(W['shape'],W['new'])
 for p in [B/'B-E51-TWO-EXTERIOR-CLOSURE-cap64.json',B/'B-E51-COLUMN-AGGREGATE-CLOSURE-cap64.json']:
    x=json.loads(p.read_text());keys+=('B/'+p.name,)
    for W in x['results']:
      if isinstance(W,dict):
       h=W.get('shape',W.get('dims'));r=W.get('new',W.get('after',W.get('rank')))
       if h is not None and r is not None:add(h,r)
 for h,r in [((51,62,62),86133),((29,33,33),14914),((3,70,88),12691)]:add(h,r)
 O['source_tables']=keys;O['initial_closed']={};A=closure(A)
 O['initial_closed']=[A[q]for q in TARGETS]
 print('same full ordinary closure (+D/B available)',O['initial_closed'],flush=True)
 if 'quick' not in argv:
  import os,sys
  sys.path.insert(0,str(E));from E45_adaptive_outer_scan import outer
  R,S=outer();P=[]
  for Q,L,i,pi in R:P.append(' '.join(map(str,(*Q,len(L),i))));P.extend(' '.join(str(t) for a in q for t in a)for q in L)
  tail='\n'.join(P)+'\n';O['balanced_stages']=[]
  for depth in range(9):
    head=f'{N} {len(R)}\n'+' '.join(str(A[q])for q in G)+'\n'
    W=json.loads(subprocess.check_output([str(E/'E45_adaptive_outer.run')],input=head+tail,text=True,stderr=subprocess.DEVNULL));stats=dict(round=depth+1,direct=len(W),targets=[A[q]for q in TARGETS])
    O['balanced_stages'].append(stats);print(stats,flush=True)
    if not W:break
    for a,b,c,b0,n,j,A0,B0,C0,*K in W:add((a,b,c),n)
    A=closure(A)
  else:raise RuntimeError('balanced fixed point did not close')
 I=A.copy();leaf={tuple(sorted(g['leaf_dims'])) for C in O['cases'] for g in C['groups']}
 O['same_leaf_prices']=[(list(q),A[q])for q in sorted(leaf)]
 O['direct_targets']=[dict(shape=z['shape'],same_baseline=A[tuple(z['shape'])],same_prices_group=sum(A[tuple(sorted(g['leaf_dims']))]for g in z['groups']))for z in O['cases']]
 O['closed_rank_table']='audit_E_F03_strong_ungrouped_cap96.txt';(D/O['closed_rank_table']).write_text(' '.join(str(A[q])for q in G)+'\n')
 for z in O['direct_targets']:add(z['shape'],z['same_prices_group'])
 J=closure(A);O['three_seed_closed_improvements']=sum(J[q]<I[q]for q in G)
 return O
if __name__=='__main__':
 t=time.time();O=read();print('independent source exact and 23 proportional pairs',[(W['shape'],W['group_rank'])for W in O['cases']],flush=True)
 (D/'audit_E_F03_common_factor_local_result.json').write_text(json.dumps(O,indent=2)+'\n')
 O=baseline(O);O['seconds']=time.time()-t
 name='audit_E_F03_strong_ungrouped'+('_quick'if 'quick'in argv else '')+'_result.json';(D/name).write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k in ('direct_targets','same_leaf_prices','seconds','three_seed_closed_improvements')},flush=True)
