"""Replace each one-leg masked M4 outer leaf by four exact Winograd M2 leaves."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,sys
from fractions import Fraction as F
from e12_circuit import Tape
from evaluate_mod_fmm import live
from slp_tools import parse,transpose,calc

def winograd(A,B,C):
    a,b,c,d=A;e,f,g,h=B;x,y,z,w=C  # trace leg order: y=C21, z=C12
    # y,z here are the coefficients of standard output entries (0,1),(1,0).
    u=c+d;v=u-a;s=a-c;t=b-v
    i=f-e;j=h-i;k=h-f;l=j-g
    w7=z+w;w6=y+w7;w5=y+w;w1=x+w6
    return ((a,b,t,d,u,v,s),(e,g,h,l,i,j,k),(w1,x,y,-z,w5,w6,w7))

def outer(bad):
    T=[Tape(16) for _ in range(3)];O=[[],[],[]]
    A,B,C=(bad+j for j in (0,1,2));A%=3;B%=3;C%=3
    for g,h in product((0,1),(0,1)):
        ix=[2*g+i for i in range(2)]
        jx=[2*(1-g)+i for i in range(2)]
        kx=[2*h+i for i in range(2)]
        X=[T[A].atom(i*4+j) for i,j in product(ix,jx)]
        Y=[T[B].atom(j*4+k) for j,k in product(jx,kx)]
        Z=[T[C].atom(k*4+i) for i,k in product(ix,kx)]
        P=winograd(X,Y,Z)
        for t,Q in zip((A,B,C),P,strict=True):O[t].extend(v.x for v in Q)
    assert all(len(q)==28 for q in O)
    return T,O

def check(bad):
    T,O=outer(bad)
    rows=[]
    for p,(t,o) in enumerate(zip(T,O)):
        V=[t.evaluate([F(int(i==j)) for i in range(16)],o) for j in range(16)]
        rows.append(V)
    nz=0
    for a,b,c in product(range(16),repeat=3):
        q=sum(x*y*z for x,y,z in zip(rows[0][a],rows[1][b],rows[2][c],strict=True))
        i,j=divmod(a,4);j1,k=divmod(b,4);k1,i1=divmod(c,4)
        l=[(i,j),(j1,k),(k1,i1)][bad]
        want=int(i==i1 and j==j1 and k==k1 and l[0]//2!=l[1]//2)
        assert q==want,(bad,a,b,c,q,want)
        nz+=bool(q)
    costs=[sum(live(t,o)[1].values()) for t,o in zip(T,O)]
    return dict(bad=bad,products=28,direct=costs,coefficient_equations=4096,nonzero=nz)

def compile(m=96,square='base'):
    p=Path(f'E33-FUSED-TRACE-SPECIALIZED-m{m}-colour-outer'+('' if square=='base' else '-'+square)+'.json')
    D=json.loads(p.read_text());norm=D['mask_patterns']
    tests=[check(i) for i in range(3)]
    pstage=D['inner_stage_full_and_zero_diagonal_by_leg'];rank=0
    total=[8*(a+b) for a,b in pstage];cover={}
    for q,t in norm.items():
        w=t['inner_terms'];bits=int(q)
        if not bits:r=48;D0=t['outer_direct']
        else:
            assert bits in (1,2,4)
            r=28;D0=tests[bits.bit_length()-1]['direct']
        total=[a+w*b for a,b in zip(total,D0)];rank+=w*r
        cover[q]=dict(inner_terms=w,outer_products=r,outer_direct=D0)
    rank0=rank+D['rebate_products'];area=4*m*(m-1)
    Q=dict(m=m,square_steiner=square,trace_side=2*m,trace_products=rank,trace_direct_per_leg=total,rebate_products=D['rebate_products'],
           rebate_direct_per_leg=D['rebate_direct'],bulk_products=rank0,bulk_linear=rank0+sum(total)+sum(D['rebate_direct'])-area,
           phase_test=tests,mask_patterns=cover)
    Path(f'E33-MASKED28-BULK-ARITHMETIC-m{m}'+('' if square=='base' else '-'+square)+'.json').write_text(json.dumps(Q,indent=2)+'\n')
    print(Q,flush=True)
if __name__=='__main__':compile(int(sys.argv[1]) if len(sys.argv)>1 else 96,sys.argv[2] if len(sys.argv)>2 else 'base')
