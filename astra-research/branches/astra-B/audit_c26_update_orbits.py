"""Count exact Q(m) update orbit costs for the C26 linear circuit, no external writes."""
from collections import Counter
import json,sys,math
from pathlib import Path
C=Path('../astra-C').resolve()
sys.path.insert(0,str(C))
import C22_symbolic_ghost as g
import five_cut_symbolic as z
from sympy import sympify
from e12_cube_steiner import targets
from e12_shifted_table_budget import gauge as gw

def key(T):return T[0],tuple(T[1]),tuple(T[2])
def q(v):return z.K.from_expr(sympify(v))
def magnitude(u):return min(str(u),str(-u))
def run():
    R=json.loads((C/'C-FMM-26-symbolic-A-kernel.json').read_text())
    W={z.decode(key(t)):q(v) for t,v in R['coeffs']}
    pivot=('edge',(1,4),4);W={t:h/W[pivot]/gw(*t,0) for t,h in W.items()}
    J={z.decode(t):g.psi(z.decode(t))/g.psi(g.P) for t in z.alltype() if g.psi(z.decode(t))}
    H=[];maps=[]
    for p,D in [(0,W),(2,J)]:
        pol=Counter();seen=set();cub={}
        for t,x in D.items():
            n=len(z.vs(*t[1]));k,V,b=t;pol[n]+=1
            if n==3:cub[k,b]=x
            elif x not in (z.one,-z.one):seen.add(magnitude(x))
        print(p,pol,len(seen),{key:str(v) for key,v in cub.items()},flush=True)
        M={}
        for k,b,patt in [(k,b,patt) for b in (0,3) for k,patt in (('triangle',False),('triangle_cube',True))]:
            x=cub.get((k,b),z.zero)
            if k=='triangle_cube':
                M[b]=(-x)/3
        assert M[0] is not None
        # For a phase with a fixed global pivot, any exact modification of the
        # eight cube vertices can be absorbed as affine labels of that tree.
        data=dict(phase=p,tag_histogram=dict(sorted(pol.items())),direct_nonunit_scale_cache=len(seen),
                  ordinary_target_drifts=[(k,b,str(v)) for (k,b),v in sorted(cub.items())])
        H.append(data)
        maps.append([[t[0],list(t[1]),t[2],str(v)] for t,v in sorted(D.items())])
    A=dict(phases=H,maps=maps)
    Path('C26-UPDATE-ORBITS.json').write_text(json.dumps(A,indent=2)+'\n');print(H,flush=True)
if __name__=='__main__':run()
