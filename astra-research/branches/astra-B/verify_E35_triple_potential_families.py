"""Exact family checks of the ternary polarization of the odd-LITA potential symmetry.

There are five equality types for the three chosen ordinary differential
potential directions. A common-colour potential can only affect the
column correction differences, whose defect factor always has zero
potential derivative, so no additional mixed types are needed here.
"""
from collections import Counter
from pathlib import Path
import sys,json,time
HERE=Path(__file__).resolve().parent;E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from verify_odd_LITA_uniform_orbit_samples import construct,ROOT,trace

def run(lo,hi):
 t0=time.monotonic();U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;out=[]
 for d in range(lo,hi+1):
    n=2*d+1;t=d-2;grid=144*t*(t-1)**2*(4*t-3)
    class C:
        D=d;w=-t;q=U._Form();defects={j:tuple(U._Form()for i in range(d+1))for j in (0,3)}
        def weight(self,i):return -t if i==d else 1
    ctx=C()
    class V(U._View):
        def __init__(self,h):
            self.D=d;self.gamma=U._Form();Q=[0]*(d+1);Q[h]=t;Q[d]=1
            self.tab={(b,i,j):U._Form({-1:grid*(0,Q[j],-Q[i],Q[i]-Q[j])[b]}) if (0,Q[j],-Q[i],Q[i]-Q[j])[b]else U._Form()for b in range(4)for i in range(d+1)for j in range(d+1)}
            self.row_sums={b:tuple(U._sum(ctx.weight(k)*self.entry(b,i,k)for k in range(d+1))for i in range(d+1))for b in (0,3)}
            self.column_sums={b:tuple(U._sum(ctx.weight(k)*self.entry(b,k,i)for k in range(d+1))for i in range(d+1))for b in (0,3)}
        def entry(self,b,i,j):return self.tab[b,i,j]
    Z=[V(j)for j in range(3)]
    for pat in ((0,0,0),(0,0,1),(0,1,0),(1,0,0),(0,1,2)):
        J=Counter();N=Counter();P=tuple(Z[i]for i in pat)
        for f,ts in trace(U,d):
            for k,(a,b,c) in zip(ts,f(ctx,P),strict=True):
                x=a.get(-1,0)*b.get(-1,0)*c.get(-1,0)
                if x:J[k[0]]+=x;N[k[0]]+=1
        assert sum(J.values())==0,(d,pat,J)
        R=dict(d=d,pattern=pat,nonzero_summands=dict(N),family_residues={k:str(v)for k,v in J.items()},violations=0);out.append(R)
    print('d',d,'five types',time.monotonic()-t0,out[-1]['nonzero_summands'],flush=True)
 (HERE/f'B-E35-LOGICAL-POTENTIAL-TRIPLE-d{lo}-{hi}.json').write_text(json.dumps(dict(samples=out,seconds=time.monotonic()-t0,scope='five equality patterns with three independent differential potential directions, exact GMP-backed Python integers'),indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:3]))
