"""Reconstruct tight support candidates and test 3-adically nontrivial Segre directions."""
from fmm_a40_sylvester_tight import *

def lines(T,i):
   D=targets(T);S=D[i];H=fast_coords(S);b={};R=set()
   for x,y in combinations(range(len(S)),2):
      h=lin_key(H[x],H[y])
      if h in b:b[h].update((x,y))
      else:b[h]={x,y}
   for h in b.values():
      if len(h)<2:continue
      # In a projected line there can be false collinear directions.
      # Split rationally using every base pair; additions only when exact.
      for i,j in combinations(sorted(h),2):
         v=[S[i][0],S[j][0]]
         uu={i,j}
         for z in h-{i,j}:
           if model([S[i][1],S[j][1],S[z][1]],True,False) and model(v+[S[z][0]],False,False):uu.add(z)
         g=tuple(sorted(t for ix in uu for t in S[ix][2]))
         if len(g)>=6:R.add(g)
   return sorted(R)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--completions',type=Path);p.add_argument('--global-lines',action='store_true')
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)]
  L=[lines(T,k) for k in range(3)] if a.global_lines else [[],[],[]]
  S=[]
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     B,C=V[i],V[j]
     P0=set();complete=True
     if a.completions:
       u=json.loads(Path(str(a.completions)+str(k)+'.json').read_bytes());complete=u['complete']
       P0.update(map(tuple,u['candidate_supports']))
     for r in L[i]+L[j]:
        if len(r)>18:raise TimeoutError('unexpected large projective line')
        for s in range(6,len(r)+1):
          P0.update(combinations(r,s))
     stats=Counter(candidate_supports=len(P0),line_components=len(L[i])+len(L[j]));Q=[]
     for r in sorted(P0,key=lambda z:(len(z),z)):
       a0=[tuple(map(F,B[x])) for x in r];b0=[tuple(map(F,C[x])) for x in r]
       rb=len(r)-len(model(a0));rc=len(r)-len(model(b0))
       if rb==1 or rc==1 or rb+rc>len(r)+1:continue
       stats['passes_Q_sylvester']+=1
       U=sat_coord([tensor(v,w) for v,w in zip(a0,b0)],len(r))
       if not any(val3(t)<0 for z in U for t in z):continue
       stats['has_extra_saturated_lattice']+=1
       points=[]
       if rb+rc==len(r)+1:
         W=tight(a0,b0);stats[f'tight_nullity_{len(W)}']+=1
         for g in rational_points(W):
            z=rank1_point(a0,b0,g)
            assert z
            b,c=z;vv=primitive(b)[1]*primitive(c)[1]
            yy=[x/vv for x in g]
            if min(map(val3,yy))>=0:continue
            points.append(dict(coefficients=list(map(str,yy)),primitive_left=primitive(b)[0],primitive_right=primitive(c)[0]))
            if len(points)>=24:break
       Q.append(dict(ids=r,projective_ranks=[rb,rc],extra_lattice_generators=[[str(x) for x in z] for z in U if any(val3(t)<0 for t in z)],points=points))
       if points:stats['supports_with_constructed_poles']+=1
       assert time.monotonic()-start<a.seconds
     print(k,stats,[(q['ids'],len(q['points'])) for q in Q[:10]],flush=True)
     S.append(dict(mode=k,complete=complete,stats=stats,supports=Q))
  report=dict(format=shape,rank=len(T),results=S,global_lines=a.global_lines,
       scope='Only the supplied completions or all supports on a projective line (one factor rank two) when requested.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
if __name__=='__main__':main()
