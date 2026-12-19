"""Recompute every diagonal orbit link and reconcile all local rank-23 certificates."""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span

def xor(X):
 r=0
 for x in X:r^=x
 return r

def audit_log(p):
 L=p.read_text().splitlines();return bool(L and L[-1].startswith('DONE 1 1 1 '))and not any(x.startswith('WIN ')for x in L)

def main():
 p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('--independent',nargs='*',type=Path,default=[]);a=p.parse_args();
 p1=Path('FMM-A411-last-quadruple-double-shift-orbits.json');p2=Path('FMM-A415-last-quadruple-Vquot-rank18-structural.json');p3=Path('FMM-A417-last-quadruple-diagonal-compact-main.json');p4=Path('FMM-A420-last-quadruple-optimal-projection-main.json');p0=Path('FMM-A412-all-but-one-four-helper-certified.json');f1,f2,f3,f4,f0=[json.loads(p.read_bytes())for p in (p1,p2,p3,p4,p0)];assert f0['current_complete_four_helper_sets']==304985750 and f0['remaining']==f2['quadruple'] and f2['projected_packet_rank']==18 and f2['last_helper_outside_W_pair_relations']==[15]
 assert f3['core']==str(p2);assert f3['source']==str(p1) and f4['source'].startswith('FMM-A419-');A={}
 for f in (f3,f4):
  for x in f['records']:
   if x['covered']:
    if x['search']=='core-only':assert x.get('projected_V',x.get('projection',{}).get('image_dim'))<=10
    else:assert x['search']=='exact-no-shorter' and audit_log(Path(x['log']))
    A[tuple(x['representative'])]=x
 assert len(A)==20
 T0=json.loads(Path(f1['known']).read_bytes());K={tuple(q['rep'])for q in T0['treated']};assert len(K)==140 and T0['final_triple_locally_ruled_out']
 source_input=p1.with_suffix('.txt');R={}
 with source_input.open()as f:
  n,k=map(int,f.readline().split());
  for _ in range(k):next(f)
  for l in f:
   i,j,*t=map(int,l.split());R[i,j]=t[:14]
 assert len(R)==n
 L={};source_log=p1.with_suffix('.log');
 for l in source_log.read_text().splitlines():
  q=l.split();
  if q[0]=='iso':
   i,j,u,v,w,*P=map(int,q[1:]);L[i,j]=(u,v,w,P)
 def matrix_basis(rows):
  B={}
  for x in rows:add(B,x,0)
  return B
 def flat(u,w):return sum(w<<(8*i)for i in pos(u))
 def verify(x,y,P,Q):
  assert len(matrix_basis(P))==7 and len(matrix_basis(Q))==8
  F=[flat(u,v)for u in P for v in Q];B=matrix_basis(R[y]);assert len(B)==len(matrix_basis(R[x]))==14
  for r in R[x]:assert in_span(B,xor(F[i]for i in pos(r)))
 pr=[];classes=Counter();maps=0
 for x in range(1,128):
  p=(2,x*129);s=p;ids=[]
  while s in L:
   assert len(ids)<10;u,v,w,P=L[s];Q=[w>>(i*8)&255 for i in range(8)];t=u,v;verify(s,t,P,Q);ids.append([list(s),list(t),P,Q]);s=t;maps+=1
  if s in K:kind='known-A403'
  else:assert s in A;kind=A[s]['search']
  classes[kind]+=1;pr.append(dict(diagonal=x,orbit=s,proof=kind,bridge=ids,log=None if s in K else A[s].get('log')))
 assert sum(classes.values())==127 and classes['known-A403']==1
 I={};files={}
 for p in a.independent:
  for r in json.loads(p.read_bytes())['records']:
   if not r['covered']:continue
   if r['search']=='exact-no-shorter':assert audit_log(Path(r['log']))
   else:assert r['search']=='core-only'
   I[tuple(r['representative'])]=r
 for s in A:
  if A[s]['search']=='core-only':I[s]=A[s]
 for p in (p0,p1,p2,p3,p4,*a.independent):files[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
 for r in [*A.values(),*I.values()]:
  if r.get('log'):
   p=Path(r['log']);files[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
 with a.out.open('x')as f:json.dump(dict(source_hashes=files,last_quadruple=f2['quadruple'],nonzero_diagonal_cases=len(pr),verified_pair_space_links=maps,case_classification=classes,compact_orbits=len(A),independently_checked_orbits=len(I),cases=pr,fully_certified_four_helper_sets=304985751,total_four_helper_sets=304985751,scope='All four-helper additions to the fixed 19-term A255 packet have rank 23 over F2 and Z. Last case reduced by rank18 of an exact projection and the unique outside-W relation; shortcut images covered by independent rank-one dyad orbit links and exact smaller projections. No claim for arbitrary packets, more than four added terms or global rank.'),f,separators=(',',':'));f.write('\n')
 print(dict(full_quadruples=304985751,total=len(pr),orbit_links=maps,proofs=classes,independently_checked_orbits=len(I)),flush=True)
if __name__=='__main__':main()
