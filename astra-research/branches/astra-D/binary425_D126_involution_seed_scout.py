"""Look for exactly pinned physical involution orbits in verified binary rectangular factorizations."""
import itertools, json, collections, math
from pathlib import Path
from binary425_D109_single_axis_tangent import bits,calc,target,D
def perm_map(P,Q,R):
 return [[P[i]*2+Q[j]for i in range(4)for j in range(2)],
         [Q[j]*5+R[k]for j in range(2)for k in range(5)],
         [R[k]*4+P[i]for k in range(5)for i in range(4)]]
def act(T,M):
 return tuple(sum(1<<p[j]for j in bits(z)) for p,z in zip(M,T))
def all_invol(n):
 for p in itertools.permutations(range(n)):
    if all(p[p[j]]==j for j in range(n)):yield p
def min_detect(P):
 Q0=list(range(4));F=[i for i in Q0 if P[i]==i]
 return len(F)
def scouts(J):
 best={}
 for i,row in enumerate(J):
  T=sorted(map(tuple,row['terms']));assert calc(T)==target and len(T)==33
  G=set(T)
  for tag,P,Q,R,M in controls:
    Y=[(u,act(u,M))for u in T]
    pairs=[u for u,v in Y if u<v and v in G]
    fixed=[u for u,v in Y if u==v]
    moved=33-2*len(pairs)-len(fixed)
    k=(len(pairs),len(fixed),-moved)
    if tag not in best or k>best[tag]['score']:
        assert 2*len(pairs)+len(fixed)<=33
        best[tag]={'score':k,'state':i,'row':P,'inner':Q,'column':R,'pairs':pairs,'fixed':fixed,'terms':T}
 return best
controls=[]
for P in all_invol(4):
 for Q in all_invol(2):
  for R in all_invol(5):
    q=sum(i!=j for i,j in enumerate(P));w=sum(i!=j for i,j in enumerate(Q));r=sum(i!=j for i,j in enumerate(R))
    if not q+w+r:continue
    if q!=4:continue
    tag=f'{q}-{w}-{r}'
    controls.append((tag,P,Q,R,perm_map(P,Q,R)))
src=Path('binary425-D119-exact-pairspan-neighbor-pool.json')
J=json.loads(src.read_bytes())['pool']
best=scouts(J)
out={'source':str(src),'states':len(J),'physical_involutions':len(controls),'max_pins_by_type':best}
Path('binary425-D126-involution-scout-results.json').write_text(json.dumps(out,indent=2)+'\n')
for k,x in best.items():print(k,x['score'],x['state'],x['row'],x['inner'],x['column'])
