"""Matched SLP arithmetic along an exact partial-projector DPS201 curve."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import json,time,sys
from flint import fmpq_mat,fmpq
from scout_DPS48_F37_curve_arithmetic import base,ref,candidate_events,emit,values
from slp_tools import calc,transpose,tensor_ok,fmt,info,prune
from projective_public import primitive

def run(filename):
    J=json.loads(Path(filename).read_bytes());L=set(J['partial_slots']);P=[fmpq_mat([[fmpq(x) for x in row]for row in W])for W in J['projectors']]
    S=[]
    for r in range(48):
        T=[]
        for a in range(3):
            u=ref[a][r]
            if a==2 or r not in L:
                T.append([((x,)if x else (),(F(1),))for x in u]);continue
            R=P[a]*fmpq_mat([[fmpq(v.numerator,v.denominator)]for v in u]);v=[F(int(R[i,0].numerator),int(R[i,0].denominator))for i in range(16)]
            if a==0:T.append([((u[i],u[i]-v[i]),(F(1),F(1)))for i in range(16)])
            else:T.append([((u[i],v[i]),(F(1),))for i in range(16)])
        S.append(T)
    W=candidate_events(S);ts={F(i,j)for i in range(-9,10)for j in range(1,10)if i};start=time.monotonic();R=[]
    for t in ts:W[t-1]+=1
    print('candidates',len(W),flush=True)
    for t,n in sorted(W.items(),key=lambda z:(-z[1],max(abs(z[0].numerator),z[0].denominator),z[0])):
        if t==-1:continue
        X=values(S,t)
        t+=1
        if t==1:assert X==ref
        E=[emit(f,A)for f,A in zip(base[:2],X[:2],strict=True)]+[(base[2],sum(info(base[2]).values()))]
        V=[U for U,c in E];a=sum(c for U,c in E)+32
        if a<=201:assert tensor_ok(calc(V[0])[1],calc(V[1])[1],calc(transpose(V[2]))[1])==[0,0,0]
        if a<201:
            for n0,U in zip(('L','R','Pt','P'),(*V,transpose(V[2])),strict=True):Path(f'DPS48-PARTIAL-PROJECTOR-CURVE-t{t.numerator}-{t.denominator}-{n0}.slp').write_text(fmt(U))
        R.append(dict(t=str(t),local_arithmetic=a,slot_costs=[c for U,c in E],event=n));print(R[-1],time.monotonic()-start,flush=True)
    R.sort(key=lambda q:(q['local_arithmetic'],-q['event']))
    Path('DPS48-PARTIAL-PROJECTOR-CURVE-ARITHMETIC.json').write_text(json.dumps(dict(source=filename,candidates=len(R),best=R[:30],cases=R,scope='same exact factors and seeded SLP augmentation, no physical isotopy search'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else 'DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json')
