"""Lossless recheck of all residual parameter strata with larger dual contractions."""
import argparse,glob,json
from itertools import product
from pathlib import Path
import numpy as np
from sympy import sympify
from fmm_involution_hk_five_support import tags,comp
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for q in json.loads(Path(f).read_text()):segre[q['id']]=q
    o=[]
    for r in json.loads(Path('C-FMM-79-HK-coalesced-mixed-pilot.json').read_text()):
        id,rect=r['id'],r['rect'];g=segre[id]['rectangles'][rect]
        A,C=(np.array(base[id][k],dtype=int) for k in ('A','C'))
        Ct=C.reshape(11,2,3).transpose(0,2,1).reshape(11,6)
        for s in r['rows']:
            X=[tuple(map(sympify,g['A'][i])) for i in s['Aindices']]
            Y=[tuple(map(sympify,g['C'][i])) for i in s['Cindices']]
            Y=[tuple(v[3*b+a] for a,b in product(range(3),range(2))) for v in Y]
            for w in s['rows']:
                if not w['potential']:continue
                pairs=[i for i in range(12) if i not in w['fix']]
                E={tuple(z['exceptions'][0]) for z in w['potential'] if z['exceptions'][0] is not None}
                F={tuple(z['exceptions'][1]) for z in w['potential'] if z['exceptions'][1] is not None}
                LX,E0=tags(X,A,pairs,0,10);LY,F0=tags(Y,Ct,pairs,1,10)
                E0=sorted(set(E0[1:])|E);F0=sorted(set(F0[1:])|F)
                out=[]
                for b in sorted(set(tuple(z['basis']) for z in w['potential'])):
                    m=sum(1<<pairs.index(i) for i in b)
                    for e in product([None]+E0,[None]+F0):
                        good,D=comp((LX,LY),e,m)
                        if good:out.append(dict(basis=b,exceptions=e,certificate=D))
                q=dict(id=id,rect=rect,Aindices=s['Aindices'],Cindices=s['Cindices'],fix=w['fix'],
                       original=w['potential'],remaining=out)
                o.append(q);print(id,rect,w['fix'],len(out),flush=True)
                Path(a.out).write_text(json.dumps(o,indent=2))
