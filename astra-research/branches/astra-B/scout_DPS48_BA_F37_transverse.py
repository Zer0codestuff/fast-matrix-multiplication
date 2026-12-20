"""F37 deformation transport inside BA-pencil chart, exact modular pilot."""
from pathlib import Path
from fractions import Fraction as F
import json,time,sys
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_transported_pair_mixing import compose,rank
from scout_DPS48_F37_curve_arithmetic import ref,values
from projective_public import primitive

def mix(A,Y,a,mode):
    R=[]
    for i,(V,U,X) in enumerate(zip(A,Y,ref[a],strict=True)):
        if mode==0:z=F(1)
        elif mode==1:
            h=next(j for j,x in enumerate(X)if x);z=V[h]/X[h]
        elif mode==2:
            h=max((i for i in range(16)if X[i]),key=lambda j:abs(X[j]));z=V[h]/X[h]
        elif mode==3:
            h=next(j for j,x in enumerate(X)if x);z=F(1);V=tuple(v*U[h]/X[h]for v in V);U=tuple(v if j!=h else X[h]for j,v in enumerate(U))
        R.append([v+z*(y-x)for v,y,x in zip(V,U,X,strict=True)])
    return R
def go():
    W=list(load());name,H=W[4];E={q['candidate']:q for q in json.loads(Path('DPS48-EXACT-AMBIENT-SYMMETRIES102.json').read_bytes())if q.get('exact')}
    X=[];tm=time.monotonic()
    for c in (8,11):
        Q=compose(H,E[c])
        for name,Y in W[:4]:
            R=[]
            for s,t,w in ((F(2,7),F(1,3),F(1,5)),(F(1,3),F(2,7),F(1,3)),(F(-1,4),F(-1,3),F(-1,4))):
                U=values(H,s);V=values(Q,t);J=values(Y,w)
                T=[]
                for l in range(4):T.append(rank(mix(U[0],J[0],0,l),mix(V[1],J[1],1,l)))
                R.append(T)
            P=dict(transport=c,F37=name,ranks=R);X.append(P);print(P,time.monotonic()-tm,flush=True)
    Path('DPS48-BA-F37-TRANSVERSE-SCOUT.json').write_text(json.dumps(X,indent=2)+'\n')
if __name__=='__main__':go()
