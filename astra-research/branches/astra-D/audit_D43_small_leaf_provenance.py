"""Reconstruct certificates and prices of the preferred multilevel-outer examples."""
from pathlib import Path
import sys,json,subprocess,re
D0=Path(__file__).resolve().parent
E=D0.parent/'astra-E';sys.path.insert(0,str(E))
from E45_adaptive_outer_scan import D,base

def run(inpaths):
 N=96;base(N)
 P=[p for p in (D0.parent).glob('astra-*/*.txt.gz')]+list(D0.parents[2].glob('*.txt.gz'))
 avail={}
 for p in P:
  m=re.match(r'(\d+)x(\d+)x(\d+)_m(\d+)_Q_',p.name)
  if m:avail[tuple(sorted(map(int,m.groups()[:3]))),int(m.group(4))]=str(p)
 J={}
 for path in inpaths:
  for t in json.loads(Path(path).read_text())['winners']:
    k=tuple(t['shape'])
    if k not in J or t['new']<J[k]['new']:J[k]=t
 # all goals from promising top rel and absolute gains plus simplest witnesses.
 allZ=sorted(J.values(),key=lambda z:-z['savings']);sm=sorted(J.values(),key=lambda z:z['new']);W=list({tuple(z['shape']):z for z in allZ[:80]+sm[:100]}.values())
 asks=sorted({tuple(x[0])for z in W for x in z['leaf_histogram']})
 use=sorted(x for x in D.A.tables if 'permissive'not in x);B=D.A.tables
 text=''.join(f'{a} {b} {c} {v} {i+1}\n'for i,k in enumerate(use)for (a,b,c),v in B[k].items())
 args=[str(D0/'audit_E_close.run'),str(N),'pad',*['x'.join(map(str,k))for k in asks]]
 R0=json.loads(subprocess.run(args,input=text,text=True,capture_output=True,check=True).stdout)
 def X(t):
  a,b,c,s,*sub=t;k=(a,b,c);r=None
  if s>0:r=min((v for h,v in B[use[s-1]].items() if all(min(p,N)==q for p,q in zip(h,k,strict=True))),default=None)
  y=[X(q) for q in sub]
  if s==0:r=a*b*c
  if s==-1:r=y[0]['rank']
  if s==-2:r=sum(z['rank']for z in y)
  if s==-3:r=y[0]['rank']*y[1]['rank']
  assert r
  O=dict(shape=k,rank=r,source=use[s-1]if s>0 else None,op=s if s<=0 else None,children=y)
  if (k,r)in avail:O['local_archive']=avail[k,r]
  return O
 T={}
 for q,(v,s)in zip(asks,R0['rows'],strict=True):
  z=X(s);assert z['rank']==v;T[q]=z
 R=[];H={}
 def leaves(z):
  if z.get('local_archive')or not z['children']:return [z]
  return [u for y in z['children']for u in leaves(y)]
 for y in W:
  V=[T[tuple(h)]for h,k,r in y['leaf_histogram']]
  dif=[(h,r,z['rank'])for (h,k,r),z in zip(y['leaf_histogram'],V,strict=True)if z['rank']>r]
  S={((tuple(u['shape'])),u['rank']):(u.get('source'),u.get('local_archive'))for z in V for u in leaves(z)}
  C=sum(not(r or n is None)for n,r in S.values())
  X0=dict(shape=y['shape'],old=y['old'],new=y['new'],savings=y['savings'],number_of_compound_recipes=len(V),closure_difference=dif,distinct_small_atoms=len(S),distinct_nonclassical_missing_atom_archives=C,leaves=[(k0,*v)for k0,v in sorted(S.items())])
  R.append(X0)
  H['x'.join(map(str,y['shape']))]=dict(recipe=y,tree=V)
 R.sort(key=lambda z:(len(z['closure_difference']),z['distinct_nonclassical_missing_atom_archives'],-z['savings']))
 O=dict(winners=R,tree=H)
 Path('audit_D43_small_leaf_provenance_result.json').write_text(json.dumps(O,indent=2)+'\n')
 print('solid',sum(not r['closure_difference']for r in R),'best-small',R[:12],flush=True)
 for q in (48,66,67):
  for r in R:
   if r['shape'][0]==q and r['savings']>1100:print(r,flush=True)
if __name__=='__main__':run(sys.argv[1:])
