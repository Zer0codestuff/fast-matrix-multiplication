"""Compile the uncut even LITA square identity in standard basis."""
from fractions import Fraction as F
from itertools import product
from random import Random
from functools import cache
from pathlib import Path
import json,sys,gc
from e12_circuit import circuit,Tape,Source,fill,tags,gauge,weighted_adjoint
from e20_lane_adjoint import synth
from e12_fused_basis import fused

class WideSource(Source):
    def __init__(self,M,full=False):
        super().__init__(M);self.full=full
        self.Y,self.g,self.shiftY=fused(M,with_g='factory',wide_steiner=True)
    def ord(self,i):
        return 0<=i<=self.d if self.full else 0<=i<self.d-1
    @cache
    def arc_delta(self,i,j,x,y):
        if not x or not y or self.cell(i,j)[2] is not None:
            z=super().arc_delta(i,j,x,y)
        else:
            z=(1 if y>0 else -1)*self.y(abs(y)-1,i,j)-(1 if x>0 else -1)*self.y(abs(x)-1,i,j)
        if self.full:self.frontier.add(abs(z.x))
        return z

def build(d,layout='base'):
    assert d>=4
    price=[(a,i if i<5 else 5 if i==d-1 else i+1) for a,i in product(range(2),range(d))]
    # fill() expects the pinned physical label order: L is label 5 even
    # when small d makes d−1 less than the other distinguished labels.
    if d<6:price=[(a,5 if i==d-1 else i) for a,i in product(range(2),range(d))]
    n=2*d
    T=[Tape(n*n) for _ in range(3)]
    def source(p):
        M=fill(p,T[p],[price]*3,[],d) if d>=6 else [[T[p].atom(i*n+j) for j in range(n)] for i in range(n)]
        return Source(M) if layout=='base' else WideSource(M,full=(layout=='full'))
    X=[source(p) for p in range(3)]
    for s in X:s.steiner=True
    O=[[],[],[]];W=[];mark=[]
    for z in tags(d):
        for p in range(3):
            y=X[p].form(z,p);assert y.x;O[p].append(y.x)
        W.append(gauge(z,d,0))
        mark.append(z[0] in ('triangle','triangle_cube') and d in z[1])
    rank=(n**3+9*n*n+17*n+12)//3
    assert len(W)==rank
    return n,T,O,W,mark,X[2].frontier

def run(d=24,layout='base'):
    n,T,O,W,M,R=build(d,layout)
    source=[sum(t.live(o)[1].values()) for t,o in zip(T[:2],O)]
    A,o,_=weighted_adjoint(T[2],O[2],W,M,R,F(d-2));a0=sum(A.live(o)[1].values())
    best=(a0,'local',A,o)
    opts={'local':a0}
    for mode in ('one','small','target'):
        Z,z=synth(T[2],O[2],W,mode);u=sum(Z.live(z)[1].values());opts[mode]=u
        if u<best[0]:best=(u,mode,Z,z)
    q,mode,Y,OO=best
    rng=Random(31623)
    for it in range(3):
        x=[F(rng.randrange(-6,7),rng.randrange(1,8)) for _ in range(n*n)]
        y=[F(rng.randrange(-6,7),rng.randrange(1,8)) for _ in range(n*n)]
        s,t=T[0].evaluate(x,O[0]),T[1].evaluate(y,O[1]);v=Y.evaluate([a*b for a,b in zip(s,t,strict=True)],OO)
        assert v==[sum(x[i*n+j]*y[j*n+k] for j in range(n)) for k in range(n) for i in range(n)]
    D=[*source,q-len(W)+n*n]
    out=dict(n=n,d=d,layout=layout,products=len(W),linears=sum(source)+q,direct=D,chosen=mode,output_portfolio=opts,dense_output_checks=3*n*n)
    Path(f'LITA-SQUARE-ARITHMETIC-n{n}'+('' if layout=='base' else '-'+layout)+'.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True);gc.collect()

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 24,sys.argv[2] if len(sys.argv)>2 else 'base')
