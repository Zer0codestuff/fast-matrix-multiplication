#!/usr/bin/env python3
"""Test composition of four independently verified curves via adjacent group span maps."""
from residual_curve_local_surgery import *
from random import Random
GROUPS=[[3,12,14,15],[1,7,8,11],[0,4,10,13],[2,5,6,9]]
BY_GROUP=['0_0_0_1','0_0_1_0','0_1_0_0','1_0_0_0']
NEXT_A=[2,3,0,1]
NEXT_B=[1,0,3,2]
def setup(name):
    D0,T,V=load(name)
    CC=[]
    for s in BY_GROUP:
        A=json.loads((D/(name+'_residual_verified_rational_curve_'+s+'.json')).read_text());CC.append([(list(map(F,a)),list(map(F,b))) for a,b in A['pade']])
    def mask(x):return {j:v for j,v in enumerate(x) if v}
    P=[[elim([mask(T[i][m]) for i in g],keep=True)[0] for m in range(2)] for g in GROUPS]
    def solve(s):
        W=[scalar_poly_factors(c,x) for c,x in zip(CC,s)]
        Q=[None]*16
        for g,I in enumerate(GROUPS):
            for i in I:
                N=[]
                for m,f in enumerate(W[g][i]):
                    if m==2:
                        N.append(f);continue
                    rem,V=push(mask(f),P[g][m]);assert not rem
                    # If other modes are projectively frozen, their gauge weights
                    # must be absorbed into the one varying mode of this group.
                    C=W[(NEXT_A if m==0 else NEXT_B)[g]]
                    U=[F(0)]*8
                    for j,v in V.items():
                        k=I[j];a=F(1)
                        for q,jj in enumerate(T[k]):
                            if q==m:continue
                            ix=next(i for i,x in enumerate(jj) if x);sc=C[k][q][ix]/jj[ix]
                            assert any(C[k][q]) and all(x*sc==y for x,y in zip(jj,C[k][q]))
                            a*=sc
                        for q,y in enumerate(C[k][m]):U[q]+=v*a*y
                    N.append(U)
                Q[i]=N
        return Q
    return D0,CC,solve
def main(name):
    D0,CC,solve=setup(name)
    rng=Random(8823)
    samples=[[F(0)]*4]
    for g in range(4):
        for v in (F(-1,7),F(2,7)):
            s=[F(0)]*4;s[g]=v;samples.append(s)
    for i,j in itertools.combinations(range(4),2):
        s=[F(0)]*4;s[i]=F(-1,7);s[j]=F(-2,7);samples.append(s)
    for i in range(15):
        samples.append([F(rng.randint(-6,6),rng.randint(11,21)) for j in range(4)])
    for s in samples:
        Q=solve(s);out={}
        for row in Q:add(out,prod(row),F(1,4))
        err=[(i,out.get(i,0)-v) for i,v in enumerate(D0['residual']) if out.get(i,0)!=v]
        print('param',list(map(str,s)),'nonzero residual error',len(err),'first',[(i,str(x)) for i,x in err[:2]],flush=True)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
