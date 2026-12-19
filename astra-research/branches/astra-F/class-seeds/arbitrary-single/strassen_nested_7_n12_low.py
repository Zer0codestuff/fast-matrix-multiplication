#!/usr/bin/env python3
"""Low 7^3 tensor cases for Strassen-squared, target rank eleven."""
from pair49_n14_low_two_step import scan
from pair49_n13_deep_exact_sat import *
from pair49_n13_eligible_peeling import examine as peel
from pair49_n14_direction_plane import examine as directions
from deep_n10_C5_fano_queue import spectral_score
from types import SimpleNamespace
import argparse

def main(args):
    F=json.loads((H/'pair49_deep_removals_classified_n12_nested7.json').read_text())
    J=H/'strassen_nested_7_n12_low.jsonl';done=set()
    if J.exists():
      for l in J.read_text().splitlines():
        try:u=json.loads(l)
        except json.JSONDecodeError:continue
        if u['closed'] or u.get('models'):done.add(u['type'])
    cache_args=SimpleNamespace(rank=11,timeout=10,quick=True,multiplicity=True)
    for i,d in sorted(enumerate(F),key=lambda y:(-len(y[1]['masks']),y[0])):
      if i in done or max(d['rank_type'])!=7 or (args.ids and i not in args.ids):continue
      T,R=d['terms'],d['rank_type'];T0=time.monotonic();L=threshold_bound(T,R,12)
      B={'lower':L[0],'ordinary':L,'substitution':[],'distinct_cuts':[]}
      d.update(type=i,certificate=B,proved_no_binary=L[0]>=12)
      rec={'type':i,'shape':R,'masks':d['masks'],'closed':d['proved_no_binary'],'K':B}
      if d['proved_no_binary']:rec['reason']='ordinary'
      for m in range(3) if not d['proved_no_binary'] else ():
        z=scan(T,R,m,10)
        if args.strong:
          for u,v in z.items():
            if v[0]>=11:continue
            Q,D=projected(T,R,m,[u]);y=threshold_bound(Q,D,11,m)
            if y[0]>v[0]:z[u]=y
        for r in (10,11):
          A=[u for u,q in z.items() if q[0]<r]
          if len(system_cols(A))<R[m]:
            B['lower']=max(B['lower'],r+1)
            B.setdefault('threshold_direction_span',[]).append((m,r,A))
        B['substitution'].append((m,sum(v[0]<11 for v in z.values()),all(v[0]>=10 for v in z.values()),z))
        if B['lower']>=12:
            rec['closed']=d['proved_no_binary']=True;rec['reason']='directions';break
      if not rec['closed'] and B['lower']<11:
        # Ambient quota >=3 with this marginal forces a replacement to
        # have >=10 terms. Disqualify length ten explicitly if needed.
        A=[list(range(1,1<<r)) for r in R]
        for m,num,_,z in B['substitution']:A[m]=[u for u,v in z.items() if v[0]<10]
        m=min(range(3),key=lambda j:spectral_score(T,R,j,A));a,b=(m+1)%3,(m+2)%3
        inp=' '.join(map(str,[v for x in T for v in x]+[v for k in (a,b,m) for v in (len(A[k]),*A[k])]))+chr(10)
        w=subprocess.run([str(H/'deep_local_fano_signal_anchor.run'),*map(str,(m,R[a],R[b],R[m],10,len(T),1)),'filters'],
                         input=inp,encoding='utf-8',capture_output=True,timeout=args.seconds)
        if w.returncode==0 and not any(l.startswith('NEW ') for l in w.stdout.splitlines()):
            assert w.stdout.splitlines()[-1].startswith('summary ')
            B['lower']=11;B['rank10_excluded_Fano']=w.stdout+w.stderr
        else:rec['rank10_nonnegative_or_unknown']=w.stdout+w.stderr
      if not rec['closed'] and B['lower']==11:
        p=peel(d,cache_args);p.update(type=i,masks=d['masks']);rec['degree_peel']=p
        if p['closed']:rec['closed']=True;rec['reason']='degree'
        else:
            c=SimpleNamespace(rank=11,conflicts=250000,max_rows=110,max_allowed=130,timeout=18,plane_deficit=2,
                              slice_count=44,cross=True,cross_data={i:p},tag='_nested7',proof_prefix='strassen_nested_7_n12_direction')
            q=directions(d,c);rec['same_mode']=q
            if q['closed']:rec['closed']=True;rec['reason']='plane_DRAT'
      if not rec['closed'] and B['lower']==11 and args.exact:
        a=SimpleNamespace(rank=11,radius=12,strong=True,seconds=args.seconds,tag='_low',disjoint=True,file_prefix='strassen_nested_7_n12_deep_exact')
        B['pair_cuts']=p.get('rankdata',[])
        if rec.get('same_mode'):
          u=rec['same_mode'];B['same_mode_forbidden_pairs']=u['plane_pairs']
          B['forced_cap1']=u['cap1'];B['banned_directions']=u['banned']
        ans=run(d,i,a);rec['SAT']=ans
        if ans['result'] is False:rec['closed']=True;rec['reason']='exact_CP'
        if ans['result'] is True:rec['models']=[ans['terms_mod2']]
      with J.open('a') as f:print(json.dumps(rec,separators=(',',':')),file=f,flush=True)
      print(i,len(d['masks']),B['lower'],rec['closed'],rec.get('reason'),round(time.monotonic()-T0,3),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--strong',action='store_true');a.add_argument('--exact',action='store_true')
    a.add_argument('--seconds',type=int,default=120);a.add_argument('--ids',type=int,nargs='*');main(a.parse_args())
