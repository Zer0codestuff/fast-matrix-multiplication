"""Exact degree-split coefficient SAT over F3. No floats or rank proxy."""
import argparse
from itertools import product, permutations
from pathlib import Path
import numpy as np
import z3 as Z
import json
from fractions import Fraction
from fmm_involution_laderman_search import internal_rows
from functools import reduce

T=tuple((p,q,p^q) for p,q in product(range(4),repeat=2))
V=(1,2,3)
V0=((0,0,0),(0,0,1),(0,0,1))
GRADE=[[i^j for i,j in product(V0[f],V0[(f+1)%3]) ] for f in range(3)]
TRUE={(3*i+k,3*k+j,3*j+i) for i,j,k in product(range(3),repeat=3)}

def le(xs,ys):
    return Z.Or(Z.And(*(a==b for a,b in zip(xs,ys))),
                *(Z.And(Z.Not(xs[i]),ys[i],*(a==b for a,b in zip(xs[:i],ys[:i]))) for i in range(len(xs))))

def solve(u,v,w,F0,ms,anchor=False,order=True,dump=None,search=None,flip=True):
    S=Z.Tactic('sat').solver(); S.set(timeout=ms)
    assert v==0
    kinds=[2]*u+[1]*w
    n=len(kinds)
    P={(s,f,i):Z.Bool(f'p_{s}_{f}_{i}') for s in range(n) for f in range(3) for i in range(9)}
    N={(s,f,i):Z.Bool(f'n_{s}_{f}_{i}') for s in range(n) for f in range(3) for i in range(9)}
    act={k:Z.Or(P[k],N[k]) for k in P}
    for k in P:S.add(Z.Not(Z.And(P[k],N[k])))
    specs=[(e,p,q) for e in (1,2,3) for p,q in product(range(2),repeat=2)]
    tags=[]
    for s,k in enumerate(kinds):
        for f in range(3):
            S.add(Z.Or(*(act[s,f,i] for i in range(9))))
            for i in range(9):
                if f<2:
                    S.add(Z.Implies(N[s,f,i],Z.Or(*(act[s,f,j] for j in range(i)))))
        grade=[[Z.Or(*(act[s,f,i] for i in range(9) if GRADE[f][i]==g)) for g in range(2)] for f in range(3)]
        if k==1:
            for f in range(3):S.add(Z.PbEq([(x,1) for x in grade[f]],1))
            for p,q,r in product(range(2),repeat=3):
                if p^q^r:S.add(Z.Not(Z.And(grade[0][p],grade[1][q],grade[2][r])))
        if k==4:
            tag=[Z.Bool(f't_{s}_{j}') for j in range(12)]
            S.add(Z.PbEq([(x,1) for x in tag],1))
            for j,(e,p,q) in enumerate(specs):
                for f,g0 in enumerate((p,q,p^q)):
                    for g in range(4):
                        if (g&e).bit_count()%2!=g0:S.add(Z.Implies(tag[j],Z.Not(grade[f][g])))
            tags.append(tag)
        else:tags.append([])
        if k==1 and F0 is not None:
            code=F0[s-u]
            for f,g in enumerate(code):S.add(grade[f][g])
        if order and s and kinds[s-1]==k and k!=1:
            prev=tags[s-1]+[z for f,i in product(range(3),range(9)) for z in (act[s-1,f,i],N[s-1,f,i])]
            curr=tags[s]+[z for f,i in product(range(3),range(9)) for z in (act[s,f,i],N[s,f,i])]
            S.add(le(prev,curr))
        if flip and k>1:
          for h in (1,):
            # Comparing signs after conjugating by h and restoring positive pivots.
            flipsg=[reduce(Z.Xor,[Z.And(act[s,f,i],*[Z.Not(act[s,f,j]) for j in range(i)]) 
                            for i in range(9) if (GRADE[f][i]&h).bit_count()%2],Z.BoolVal(False))
                    if any((GRADE[f][i]&h).bit_count()%2 for i in range(9)) else Z.BoolVal(False)
                    for f in (0,1)]
            fix=(flipsg[0],flipsg[1],Z.Xor(flipsg[0],flipsg[1]))
            base=[];other=[]
            for f,i in product(range(3),range(9)):
                base.append(N[s,f,i])
                d=Z.Xor(fix[f],Z.BoolVal(bool((GRADE[f][i]&h).bit_count()%2)))
                other.append(Z.And(act[s,f,i],Z.Xor(N[s,f,i],d)))
            S.add(le(base,other))
    if anchor:
        assert (u,v,w)==(10,0,3) and not order and not flip
        rows,_,_=internal_rows()
        rows=sorted(rows,key=lambda x:-len(x[0]))
        U=np.empty((13,3,9),dtype=int)
        for s,(o,h,F,M) in enumerate(rows):
            assert len(o)==kinds[s]
            for f,i in product(range(3),range(9)):
                d=Fraction(float(F[f,i]))
                U[s,f,i]=(d.numerator*pow(d.denominator,-1,3))%3
        for s in range(n):
            for f in (0,1):
                if next(d%3 for d in U[s,f] if d%3)==2:U[s,f]*=-1; U[s,2]*=-1
        for s,f,i in product(range(n),range(3),range(9)):
            d=U[s,f,i]%3; S.add(P[s,f,i]==bool(d==1),N[s,f,i]==bool(d==2))
    ncoords=0
    for i,j,k in product(range(9),repeat=3):
        if GRADE[0][i]^GRADE[1][j]^GRADE[2][k]:continue
        J=(i,j,k);ncoords+=1
        row=[]
        for s,weight in enumerate(kinds):
            a=Z.And(*(act[s,f,t] for f,t in enumerate(J)))
            y=Z.Xor(Z.Xor(N[s,0,i],N[s,1,j]),N[s,2,k])
            if weight%3==2:y=Z.Not(y)
            pos=Z.And(a,Z.Not(y)); neg=Z.And(a,y)
            row.extend((pos,Z.Not(neg)))
        t=int(J in TRUE)
        S.add(Z.Or(*(Z.PbEq([(v,1) for v in row],q) for q in range((n+t)%3,2*n+1,3))))
    if dump:Path(dump).write_text(S.to_smt2())
    r=S.check()
    out=dict(signature=(u,v,w),fixed_grades=F0,field=3,coordinates=ncoords,status=str(r),anchor=anchor)
    if r==Z.unknown:out['reason']=S.reason_unknown()
    if r==Z.sat:
        M=S.model();get=lambda x:int(Z.is_true(M.eval(x,model_completion=True)))
        Q=np.array([[[get(P[s,f,i])-get(N[s,f,i]) for i in range(9)] for f in range(3)] for s in range(n)])
        # independent tensor verification
        actual=np.zeros((9,9,9),dtype=int)
        for t in product(range(9),repeat=3):
            if GRADE[0][t[0]]^GRADE[1][t[1]]^GRADE[2][t[2]]:continue
            val=sum(kinds[s]*mathprod(Q[s,f,j] for f,j in enumerate(t)) for s in range(n))
            actual[t]=val%3
        assert all(actual[t]==int(t in TRUE) for t in product(range(9),repeat=3))
        out['coefficients']=Q.tolist()
        out['exact_verified']=True
    return out

def mathprod(xs):
    ans=1
    for x in xs:ans*=int(x)
    return ans

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--u',type=int,default=10);p.add_argument('--v',type=int,default=0);p.add_argument('--w',type=int,default=2)
    p.add_argument('--fixed');p.add_argument('--ms',type=int,default=120000)
    p.add_argument('--out',required=True);p.add_argument('--dump')
    p.add_argument('--anchor',action='store_true');p.add_argument('--unordered',action='store_true')
    a=p.parse_args()
    F=tuple(tuple(map(int,x)) for x in a.fixed.split(',')) if a.fixed else None
    d=solve(a.u,a.v,a.w,F,a.ms,dump=a.dump,anchor=a.anchor,order=not(a.unordered or a.anchor),flip=not a.anchor)
    Path(a.out).write_text(json.dumps(d,indent=2))
    print({k:v for k,v in d.items() if k!='coefficients'})
