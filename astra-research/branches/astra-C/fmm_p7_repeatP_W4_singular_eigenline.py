"""One-rank-one graph map: exact eigenline restrictions for regular opposite swapped kernel."""
from pathlib import Path
from itertools import combinations
import sympy as s,json
H=Path('fmm_p7_repeatP_W4_mixed_cross_observation.py').read_text();exec(H[:H.index('O={}\nfor ph')]);out={}
for ph in range(3):
 L=mat(s.Matrix([[1,0],[0,1],[0,-w**ph],[-w**(-ph),0]]));LC=L.applyfunc(lambda z0:z0*z0);MY=mat((L.T*H.T).col_join(LC.T).inv()[:,2:]);GL=mat(L.T*H*L);VL=mat((-MY.T*H.T*L).col_join(s.zeros(1,2)));Gl=cent(W,VL)
 O=[]
 for i,j in combinations(range(3),2):
  d=Gl[i,:]-Gl[j,:];l=s.Matrix([d[1],-d[0]]);p=c((Gl[i,:]*l)[0]**2-(l.T*GL*l)[0]/2);print(ph,i,j,'l',l,'error',p,flush=True)
  O.append({'pair':[i,j],'line':str(l),'error':str(p)})
 out[str(ph)]=O
Path('C-FMM-633-repeatP-W4-singular-eigenline.json').write_text(json.dumps(out,indent=2))
