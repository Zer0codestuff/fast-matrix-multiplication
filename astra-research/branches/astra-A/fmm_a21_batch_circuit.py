"""Find exact public seeds worth circuit elimination; keep a bounded local inventory."""
from fmm_a20_graph_circuit import *
import re,subprocess,csv
sys.path.insert(0,str(Path('../../..').resolve()))
import benchmarks

def ingredients(T):
    D=targets(T);M={}
    for k in range(3):
       G=defaultdict(set)
       for u in [(k+1)%3,(k+2)%3]:
         for _,_,g,_ in D[u]:
           for i,j in combinations(g,2):G[i].add(j);G[j].add(i)
       L=[]; seen=set()
       for i in sorted(G):
         if i in seen:continue
         Q={i};Z=Q
         while Q:
           Q=set().union(*(G[j] for j in Q))-Z
           Z|=Q
         seen|=Z;L.append(Z)
       M[k]=L
    return M

def main():
  p=argparse.ArgumentParser()
  p.add_argument('out',type=Path);p.add_argument('root',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-inputs',type=int,default=180);a=p.parse_args()
  start=time.monotonic();a.out.mkdir(exist_ok=True)
  d,_,date=benchmarks.read_snapshot()
  r1={}
  with Path('../../../results.csv').open() as q:
     for o in csv.DictReader(q):
        s=tuple(map(int,o['format'].split('x')));r1[s]=int(o['products'])
  d['existing_local']=r1
  rank,src=benchmarks.close(d);C=[]
  for field in ('ZT','Z','Q','serendipitous_base'):
    for path in sorted((a.root/field).glob('*.json')):
      m=re.match(r'(\d+)x(\d+)x(\d+)_m(\d+)',path.name)
      if not m:continue
      a0,b,c,R=map(int,m.groups()); sh=tuple(sorted((a0,b,c)))
      if a0<3 or c>13 or R>310 or R<=35:continue
      if R>rank[sh]:continue
      shape=tuple(map(int,m.groups()[:3]))
      C.append((field,shape,R,path))
  interesting={(4,5,6),(5,6,7),(5,5,5),(6,6,6),(4,4,4),(3,3,3),(7,7,9)}
  C.sort(key=lambda t:(tuple(sorted(t[1])) not in interesting,t[0] not in ('Q','Z','ZT'),t[2],t[3].name))
  seen=set();heads=[];stats=Counter();repeat=0;ok=True; entries=[]
  for field,sh,R,p in C:
     if time.monotonic()-start>a.seconds or stats['tested_unique']>=a.max_inputs:ok=False;break
     h=hashlib.sha256(p.read_bytes()).hexdigest()
     if h in seen:continue
     seen.add(h);stats['tested_unique']+=1
     try:_,T=data(p)
     except (AssertionError,TypeError,KeyError,ValueError):
        stats['unsupported_format_skipped']+=1
        continue
     M=ingredients(T);V={};wc=0
     for k,L in M.items():
        H=[tuple(map(calc_mod,t[k])) for t in T]
        V[k]=[len(g) for g in L if model([H[i] for i in sorted(g)],True,False)]
        wc+=len(V[k])
     if wc:
        stats['potential_components']+=1
        H=dict(format=sh,rank=R,source=str(p),potential=V,comparison=rank[tuple(sorted(sh))])
        heads.append(H);print(H,flush=True)
     stats['component_total']+=sum(len(z) for z in M.values())
     entries.append(dict(source=str(p),sha256=h,format=sh,rank=R,components={k:sorted(len(g) for g in L) for k,L in M.items()},modular_potential=V))
  report=dict(checked=stats,eligible_paths=len(C),complete=ok,potential=heads,reference_snapshot=date,prime=P,entries=entries)
  f=a.out/'inventory.json'
  with f.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  for i,t in enumerate(heads):
     if time.monotonic()-start>a.seconds+35:break
     target=a.out/f'potential-{i:03}.json'
     if target.exists():continue
     cmd=[sys.executable,'-B','fmm_a20_graph_circuit.py',t['source'],str(target),'--depth','10','--seconds','4']
     y=subprocess.run(cmd,capture_output=True,text=True,timeout=10)
     print(y.stdout.strip(),y.stderr.strip(),flush=True)
     if target.exists():
       o=json.loads(target.read_bytes())
       if o.get('new_rank') is not None:break
if __name__=='__main__':main()
