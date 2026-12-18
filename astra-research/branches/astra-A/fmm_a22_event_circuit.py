"""Look for a rank-decreasing connected circuit after any first rational flip event."""
from fmm_a21_batch_circuit import *
from fmm_a03_targeted_flips import inspect,flipped,render

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  N,base=inspect(T);stats=Counter(); complete=True
  cand=a.out.with_name(a.out.stem+'-candidates');cand.mkdir(exist_ok=True)
  notes=[]
  for ix,(g,x,y,l) in enumerate(N):
      if time.monotonic()-start>a.seconds:complete=False;break
      V=flipped(T,g,x,y,l);M=ingredients(V);stats['neighbors']+=1
      P0={};dep=False
      for k,L in M.items():
         H=[tuple(map(calc_mod,t[k])) for t in V]
         r=[len(w) for w in L if model([H[i] for i in sorted(w)],True,False)]
         P0[k]=r
         if r:dep=True
      if not dep:continue
      stats['neighbors_with_modular_dependency']+=1
      row=dict(first=[g,x,y,str(l)],dependent_component_sizes=P0)
      X=cand/f'neighbor-{ix:03}.json';R=cand/f'neighbor-{ix:03}-audit.json'
      render(shape,V,X)
      z=subprocess.run([sys.executable,'-B','fmm_a20_graph_circuit.py',str(X),str(R),'--depth','12','--seconds','3'],
                        capture_output=True,text=True,timeout=8)
      if R.exists():
         s=json.loads(R.read_bytes());row['audit']=s
         if s.get('new_rank') is not None:
            notes.append(row);stats['rank_drop_found']+=1;break
      else:row['stderr']=z.stderr[-500:]
      notes.append(row)
  report=dict(format=shape,old_rank=len(T),new_rank=next((x.get('audit',{}).get('new_rank') for x in notes if x.get('audit',{}).get('new_rank')),None),
            stats=stats,complete=complete,finite_event_count=len(N),notes=notes,
            scope='Conclusions after collision-creating rational first flips; absence of such collisions preserves independence within original components.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print({k:v for k,v in report.items() if k!='notes'})
if __name__=='__main__':main()
