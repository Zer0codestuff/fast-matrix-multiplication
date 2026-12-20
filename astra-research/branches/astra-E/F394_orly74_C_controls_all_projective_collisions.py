"""Complete rational projective C-ray collisions for the three exact affine controls."""
from itertools import combinations
from collections import Counter
from flint import fmpq,fmpq_poly,fmpq_mat
from F40_cross_group_rank_substitution import cols,rows,ys,null,try_column
from F258_stock_arithmetic_exact_beam import get
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path):
 tt=time.perf_counter();J=json.loads((p/path).read_text());q,T=get(J['raw']);C=[U[2]for U in T];n=len(T);c=len(C[0]);S=J['C_shift_slots'];D=[[fmpq(0)]*c for s in C]
 L=sum(S,[]);g0={u:i for i,V in enumerate(S)for u in V}
 for g,V in zip(L,J['C_shift_entries'],strict=True):
   for j,w in V:D[g][j]=fmpq(w)
 R=[];H=Counter()
 def show(V):return [[i,str(w)]for i,w in enumerate(V)if w]
 for x,y in combinations(range(n),2):
   g1,g2=g0.get(x,-1),g0.get(y,-2)
   if g1==g2 and g1>=0:
      A=[fmpq_poly([a,b])for a,b in zip(C[x],D[x],strict=True)];B=[fmpq_poly([a,b])for a,b in zip(C[y],D[y],strict=True)];G=fmpq_poly()
      for i,j in combinations(range(c),2):
         v=A[i]*B[j]-A[j]*B[i]
         if v:G=G.gcd(v)if G else v
         if G and not G.degree():break
      assert G # distinct raw rays
      for z,e in G.roots():
         R.append(dict(pair=[x,y],z_fixed={g1:str(z)},method='common-variable exact wedge gcd'));H['same control isolated']+=1
   else:
      A=fmpq_mat([C[x]]+([D[x]]if g1>=0 else [])).transpose();B=fmpq_mat([C[y]]+([D[y]]if g2>=0 else [])).transpose()
      assert A.rank()==A.ncols() and B.rank()==B.ncols()
      F=fmpq_mat([v+[-w for w in u]for v,u in zip(A.tolist(),B.tolist(),strict=True)])
      Z=null(F)
      if not Z.ncols():continue
      if Z.ncols()==1:
         W=Z.entries();a,b=W[0],W[A.ncols()]
         if not a or not b:
             H['infinite only']+=1;continue
         U=A*fmpq_mat(A.ncols(),1,W[:A.ncols()])
         R.append(dict(pair=[x,y],controls=[g1,g2],z_fixed=dict([(g1,str(W[1]/a))]if g1>=0 else [])|dict([(g2,str(W[-1]/b))]if g2>=0 else []),
                       method='exact 1D intersection',ray=show([u/a for u in U.entries()])))
         H['isolated control constraints']+=1
      else:
         R.append(dict(pair=[x,y],controls=[g1,g2],common_projective_line=True,relation_matrix=[[str(w)for w in V]for V in Z.tolist()]))
         H['same projective lines']+=1
 J0=dict(source=path,counts=H,pairs=R,seconds=time.perf_counter()-tt,scope='Exhaustive projective collisions of any two C factors at finite rational three-control parameters, independent of the A chart. Repeated C alone does not reduce rank.')
 (p/'F394-ORLY74-C-AFFINE-CONTROL-COLLISIONS.json').write_text(json.dumps(J0,separators=(',',':'))+'\n')
 print(J0,flush=True)
if __name__=='__main__':run(sys.argv[1])
