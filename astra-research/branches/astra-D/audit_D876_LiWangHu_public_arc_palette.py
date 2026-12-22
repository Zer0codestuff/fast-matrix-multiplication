#!/usr/bin/env python3
"""Read the public Li-Wang-Hu Appendix A as inert rational tensor data."""
import re,html,json,hashlib
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import numpy as np
from sympy import symbols, sympify, cancel
from flint import nmod_mat,fmpz_mat
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def parse():
    f=Path('D876-LiWangHu-arxiv-2607.15069v2-public.html').read_text()
    i=f.index('alttext="i=1"');Xs=[]
    t=symbols('t')
    for s in re.findall(r'alttext="([^"]*)"',f[i:]):
        x=html.unescape(s).strip()
        if x.startswith('i=') and x[2:].isdigit():Xs.append([int(x[2:])])
        if x.startswith('\\begin{matrix}') and Xs and len(Xs[-1])<=3:
            y=x.replace('\\begin{matrix}','').replace('\\end{matrix}','')
            z=[]
            for w in re.split(r'&|\\\\',y):
                w=re.sub(r'\\tfrac\{([^{}]+)\}\{([^{}]+)\}',r'((\1)/(\2))',w.strip())
                w=re.sub(r'([0-9\)])t',r'\1*t',w)
                assert re.fullmatch(r'[0-9t()/+*\-]+',w)
                z.append(cancel(sympify(w,locals={'t':t})))
            assert len(z)==16;Xs[-1].append(z)
        if Xs and Xs[-1][0]==48 and len(Xs[-1])==4:break
    assert len(Xs)==48 and all(k==i+1 for i,(k,*v)in enumerate(Xs))
    return t,[x[1:]for x in Xs]
def ck(X,p=1009):
    F=[ints(Z)[0]for Z in zip(*X)]
    out=[]
    for z in F:
        z=z.astype(np.int64)
        total=0;bad=0;ex=[]
        for i,j,k in combinations(range(48),3):
            total+=1
            q=z[[i,j,k]]
            if nmod_mat(3,16,q.reshape(-1).tolist(),p).rank()<3 and fmpz_mat(3,16,q.reshape(-1).tolist()).rank()<3:
                bad+=1;ex.append([i+1,j+1,k+1])
        out.append(dict(triples_tested=total,dependent=bad,examples=ex[:]))
    return out
def main():
    t,T=parse();b=[]
    for u in (Q(1,4),Q(1,2),Q(1)):
        Y=[[[Q(str(x.subs(t,u)))for x in z]for z in q]for q in T]
        for a,b0,c in product(range(16),repeat=3):
            assert sum(x[a]*y[b0]*z[c]for x,y,z in Y)==int(a%4==b0//4 and b0%4==c//4 and c%4==a//4)
        b.append(dict(Li_parameter=str(u),triples=ck(Y)))
    tape=load()
    U0=[[[Q(str(x.subs(t,Q(1,4))))for x in z]for z in q]for q in T]
    o=dict(source='arxiv:2607.15069v2 Appendix A',fixed_leg=[all(not x.free_symbols for q in T for x in q[i])for i in range(3)],
           values=b,DPS_accurate_base=ck(tape),same_coefficient_order_at_Li_1_over_4=U0==tape)
    d=json.dumps(o,indent=2)+'\n';Path('audit-D876-LiWangHu-public-arc-palette.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),[[(z['dependent'])for z in v['triples']]for v in b],[z['dependent']for z in o['DPS_accurate_base']],flush=True)
if __name__=='__main__':main()
