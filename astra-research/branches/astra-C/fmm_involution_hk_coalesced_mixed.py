"""Exact parametric mixed cuts for richer Segre components of coalesced HK seeds."""
import argparse,glob,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import sympify
from fmm_involution_hk_five_support import tags,comp

def variants(n):
    if n==1:return ((0,),)
    assert n==2
    return ((0,1),(0,),(1,))

def classify(A,C,g,lim,minimum,allow):
    K=[tuple(map(sympify,row)) for row in g['A']]
    Z=[tuple(map(sympify,row)) for row in g['C']]
    Z=[tuple(v[3*b+a] for a,b in product(range(3),range(2))) for v in Z]
    Ct=C.reshape(11,2,3).transpose(0,2,1).reshape(11,6)
    out=[]
    for I,J in product(variants(len(K)),variants(len(Z))):
        R=sorted(set.union(*(set(g['basis_supports'][len(Z)*i+j]) for i,j in product(I,J))))
        if len(R)<minimum:continue
        X=[K[i] for i in I];Y=[Z[j] for j in J]
        rows=[]
        for fix in combinations(range(12),2):
            B=sorted(set(R+[11])-set(fix))
            if len(B)<3:continue
            if len(R)==2 and len(B)<3:continue
            pairs=[i for i in range(12) if i not in fix]
            LX,E=tags(X,A,pairs,0,lim);LY,F=tags(Y,Ct,pairs,1,lim)
            possible=[]
            checked=0;bad=0
            for b in combinations(B,3):
                M=sum(1<<pairs.index(i) for i in b)
                for e in product(E,F):
                    s,D=comp((LX,LY),e,M)
                    if s:possible.append(dict(basis=b,exceptions=e,certificate=D))
                    else:bad+=1
                    checked+=1
            rows.append(dict(fix=fix,checked=checked,rejected=bad,potential=possible))
        out.append(dict(Aindices=I,Cindices=J,possible_relation_support=R+[11],rows=rows,
                        tested=sum(x['checked'] for x in rows),rejected=sum(x['rejected'] for x in rows)))
    return out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--limit',type=int,default=4);P.add_argument('--minimum',type=int,default=3)
    P.add_argument('--ids',default='0,1,4,8,9,16,28,43,47');a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for q in json.loads(Path(f).read_text()):segre[q['id']]=q
    out=[]
    for i in map(int,a.ids.split(',')):
        d=segre[i];assert d['classification']=='rectangles'
        A,C=(np.array(base[i][k],dtype=int) for k in ('A','C'))
        for j,g in enumerate(d['rectangles']):
            rows=classify(A,C,g,a.limit,a.minimum,True)
            if not rows:continue
            r=dict(id=i,rect=j,tested=sum(x['tested'] for x in rows),rejected=sum(x['rejected'] for x in rows),rows=rows)
            out.append(r);print(i,j,r['tested'],r['rejected'],flush=True)
            Path(a.out).write_text(json.dumps(out,indent=2))
