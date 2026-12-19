"""Restrict E50 profile algebra to named targets, but exhaust ALL two-level width differences."""
from pathlib import Path
from itertools import permutations
import sys,json,subprocess
here=Path(__file__).resolve().parent
E=here.parent/'astra-E';N=96;mode='expanded_astra'
G=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
A={k:int(r)for k,r in zip(G,(E/f'E48-rank-table-{mode}-adaptive-cap{N}.txt').read_text().split(),strict=True)}
for file in [f'E48-gauged-outer-{mode}-cap{N}.json',f'E49-strassen-unbalanced-{mode}-d10-cap{N}.json',f'E50-all-unbalanced-outer-{mode}-d5-cap{N}.json']:
 for x in json.loads((E/file).read_text())['winners']:
    k,v=(tuple(x['shape']),x['gauged'])if isinstance(x,dict)else(tuple(x[:3]),x[4]);A[k]=min(A[k],v)
Z=''.join(f'{a} {b} {c} {v} 1\n'for (a,b,c),v in A.items())
C=subprocess.run([str(here/'audit_E_close.run'),'96','pad','allranks'],input=Z,text=True,stdout=subprocess.PIPE,check=True)
A={tuple(r[:3]):r[3]for r in json.loads(C.stdout)}
exact=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())
P=[];M=[]
for x in exact:
 Q=x['source']['shape'];r=x['source']['rank']
 for p in permutations(range(3)):
    K=[Q[j]for j in p]
    M.append((x['source_id'],p,K,r))
    P.append(' '.join(map(str,(*K,r,len(M)-1))))
    for j in p:
      for V in x['flags'][j]:P.append(str(len(V))+' '+' '.join(str(v)+' '+str(i)for i,(v,g)in enumerate(V)))
Q='\n'.join(P)+'\n';width=96
raw=' '.join(str(A[k])for k in G)+'\n'
B=subprocess.run([str(here/'audit_D41_all_two_level_widths_targets.run'),*sys.argv[1:]],input=f'{N} {len(M)} {width}\n'+raw+Q,text=True,stdout=subprocess.PIPE,check=True)
W={}
for a,b,c,b0,n,j,A0,B0,C0,x0,x1,x2,y0,y1,y2,m0,m1,m2,*K in json.loads(B.stdout):
 q=(x0,x1,x2);t=(y0,y1,y2);assert sum(v*A[tuple(sorted(t[i]if z&(1<<i)else q[i]for i in range(3)))]for z,v in enumerate(K))==n
 W[a,b,c]=dict(shape=(a,b,c),ordinary_closed=b0,all_two_level_best=n,source=M[j],low=q,high=t,large_counts=(m0,m1,m2),profile=K,flags=(A0,B0,C0))
for k in sys.argv[1:]:
 q=tuple(map(int,k.split('x')))
 if q not in W:W[q]=dict(shape=q,ordinary_closed=A[q],all_two_level_best=A[q],strict_direct_improvements=False)
print(list(W.values()),flush=True)
Path('audit_D41_all_two_level_widths_targets_result.json').write_text(json.dumps(list(W.values()),indent=2)+'\n')
