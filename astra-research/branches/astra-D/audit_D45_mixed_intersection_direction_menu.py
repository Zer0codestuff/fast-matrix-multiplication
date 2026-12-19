"""Compare complete nested flags against one-layer mixed-intersection canonical ray menu."""
from pathlib import Path
import json,sys,subprocess
from audit_D38_multilevel_mixedcell_counterexample import menu,prim,closure,null,ray
from audit_D38_multilevel_frontier import data
from sympy import Matrix,eye

def run(P):
 O,_=data(P);rows=[];models={}
 for i,(V,T,G0)in O.items():
  R=V['source']['rank']
  for j,d in enumerate(V['source']['shape']):
   if d!=3:continue
   T1=[tuple(U[(j+l)%3]for l in range(3))for U in T];_,A,S=menu(T1)
   I=tuple(map(tuple,eye(3).tolist()))
   L=closure([null(v,3)for v in A],3,True)+[I]
   R0=closure(S,3,False)+[I]
   G=sorted({ray(z)for X in L for Y in R0 for z in null(null(X,3)+null(Y,3),3)})
   assert G
   C=V['complete_flags'][j];rows.append(f'{i} {j} {R} {len(G)} {len(C)}')
   rows.extend(' '.join(map(str,v))for v in G)
   for X,Y in zip(A,S,strict=True):
    for Z in X,Y:
      W=[prim(tuple(Matrix([z])))for z in Z if any(z)]
      rows.append(str(len(W))+' '+' '.join(str(x)for p in W for x in p))
   rows.extend(' '.join(map(str,m))for m,H in C)
   models[(i,j)]=(V,C)
 p=subprocess.run(['./audit_D38_public_separate_menu.run'],input=f'{len(models)}\n'+'\n'.join(rows)+'\n',text=True,stdout=subprocess.PIPE,check=True)
 A=[]
 for s in p.stdout.splitlines():
   i,j,rays,exact,missing,*ix=map(int,s.split());assert len(ix)==missing
   V,C=models[i,j];A.append(dict(source_id=i,source=V['source'],axis=j,tested_distinct_menu_rays=rays,exact_profiles=exact,missing_profiles=[dict(i=k,masks=C[k][0],gauge=C[k][1])for k in ix]))
 assert all(not q['missing_profiles']for q in A)
 print([(q['source_id'],q['axis'],q['tested_distinct_menu_rays'],q['exact_profiles'],len(q['missing_profiles']))for q in A],flush=True)
 Path('audit_D45_mixed_intersection_direction_menu_result.json').write_text(json.dumps(A,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
