"""Independently replay named arithmetic comparator on old and deformed rank-63 rank decompositions."""
from pathlib import Path
import sys,json,time
from F208_local_GL2_arithmetic_deformations import get
from F175_r45_independent_receiver_atlas import p
sys.path.insert(0,str(p.parent/'astra-B'))
from rectangular_cse import optimize,transpose
from F206_rational_pencil_arithmetic_optimizer import arith

def run(paths):
   D=[]
   for name in paths:
      q,T=get(name);r=len(T);A,B,C=list(zip(*T));_,_,F=arith(A,B,C)
      S=[q[0]*q[1],q[1]*q[2],r];results=[]
      for mode in (1,2):
         v=[]
         for j,(L,n) in enumerate(zip(F,S,strict=True)):
            assert all(w.denominator==1 for U in L for k,w in U)
            L=[tuple((k,int(w))for k,w in z)for z in L]
            O=[]
            for rev in (0,1):
               X,m=(transpose(L,n),len(L))if rev else (L,n)
               a=optimize(X,m,mode,2);a['orientation']='transpose' if rev else 'direct'
               off=n-len(L)if rev else 0
               a['actual_adds']=a['additions']+off;a['actual_scalars']=a['scalars']
               O.append(a)
            v.append(min(O,key=lambda z:(z['actual_adds']+z['actual_scalars'],z['actual_adds'],z['orientation'])))
         a=dict(mode=mode,additions=sum(z['actual_adds']for z in v),scalars=sum(z['actual_scalars']for z in v),verified_maps=v)
         results.append(a);print(name,mode,a['additions'],a['scalars'],flush=True)
      D.append(dict(source=name,shape=q,products=r,results=results))
      (p/'F209-3x3x9-C411-MATCHED-NATIVE-CSE-REPLAY.json').write_text(json.dumps(D,indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1:])
