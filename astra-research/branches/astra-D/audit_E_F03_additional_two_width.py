"""Targeted stronger control for F03: all two widths, exact Q flag catalog and same rank<=64 outer labels."""
from pathlib import Path
from itertools import permutations
from collections import defaultdict
import json,subprocess,sys
from audit_E_F03_common_factor import E,D,TARGETS
N=96;G=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
table=D/'audit_E_F03_strong_ungrouped_cap96.txt'
extra=len(sys.argv)>1
if extra:TARGETS=[tuple(map(int,u.split('x')))for u in sys.argv[1:]];table=D/'audit_E_F12_homogeneous_cap96.txt'
A=dict(zip(G,map(int,table.read_text().split()),strict=True))
allJ=[];links=[];P=[]
def store(Q,r,pat,src):
 for pi in permutations(range(3)):
  K=tuple(Q[a]for a in pi);links.append([K,r,src,pi]);P.append(' '.join(map(str,(*K,r,len(links)-1))))
  for a in pi:
   for v in pat[a]:P.append(str(len(v))+' '+' '.join(str(m)+' '+str(i)for i,m in enumerate(v)))
J=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text());seen=set()
for x in J:
 q=x['source'];Q=q['shape'];r=q['rank'];seen.add((tuple(sorted(Q)),r));store(Q,r,[[[v for v,g in z]for z in Z]for Z in x['flags']],q['file']+' GL_Q')
J=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text())
M=defaultdict(set)
for z in J['sources']:
 Q=z['shape'];r=z['rank']
 if not 0<r<=64:continue
 V=z['masks'];W=[]
 for j,qq in enumerate(Q):
   R=[set()for _ in range(qq)]
   for f in range((1<<qq)-1):
     m=sum(1<<l for l,L in enumerate(V)if not(L[j][0]&f and L[j][1]&f));R[f.bit_count()].add(m)
   W.append([sorted(v for v in l if not any(w!=v and w|v==w for w in l))for l in R])
 # Existing target C++ uses one fixed rank/outer shape; sub-batches by rank preserve exactness.
 M[r].add((tuple(Q),tuple(tuple(tuple(w)for w in L)for L in W),z['file']))
raw=' '.join(str(A[q])for q in G)+'\n';arg=['x'.join(map(str,q))for q in TARGETS]
B=dict(A);W={}
def run():
 if not links:return
 X=f'{N} {len(links)} {N}\n'+raw+'\n'.join(P)+'\n'
 Y=subprocess.check_output([str(D/'audit_D41_all_two_level_widths_targets.run'),*arg],input=X,text=True,stderr=subprocess.DEVNULL)
 for a,b,c,b0,n,j,A0,B0,C0,x0,x1,x2,y0,y1,y2,m0,m1,m2,*K in json.loads(Y):
  q=a,b,c;lo=(x0,x1,x2);hi=(y0,y1,y2);assert sum(v*A[tuple(sorted(hi[i]if z&(1<<i)else lo[i]for i in range(3)))]for z,v in enumerate(K))==n
  if B[q]>n:B[q]=n;W[q]=dict(shape=q,old=b0,new=n,source=links[j],low=lo,high=hi,large_counts=(m0,m1,m2),profile=K)
 links.clear();P.clear()
run();print('paired Q catalog',[(k,B[k])for k in TARGETS],flush=True)
for r,I in sorted(M.items()):
 for Q,V,F in I:store(Q,r,V,F)
 run()
 if len(W):print(r,[(k,B[k])for k in TARGETS],flush=True)
O=dict(scope='all two-level positive widths and exact prior GL_Q profiles on E48 catalogue, plus every coordinate support subset on 137 eligible F03 outer sources with rank at most 64; pricing frozen at independently ordinary and balanced-adaptive fixed point',additional_sources=sum(len(I)for I in M.values()),targets=[dict(shape=q,prior=A[q],strongest_all_two_level=B[q],witness=W.get(q))for q in TARGETS]);print(O,flush=True)
(D/('audit_E_F03_additional_two_width_result.json' if not extra else 'audit_E_F12_additional_two_width_result.json' if len(TARGETS)==3 else 'audit_D62_additional_two_width_result.json' if TARGETS==[(46,82,92)] else 'audit_D64_additional_two_width_result.json')).write_text(json.dumps(O,indent=2)+'\n')
