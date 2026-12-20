#!/usr/bin/env python3
"""Materialize the integral 16-square correlated-box plumbing check."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import hashlib,json,sys
D=Path(__file__).resolve().parents[3]/'ultra-two-square'
sys.path.insert(0,str(D));sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import rect_inputs
import engine
from lita_signed_full import write
from certify_macro_policy import all_words

def make(path):
    logs=Path(__file__).with_name('catalog-finite-cross.log')
    rows=[json.loads(l)for l in logs.read_text().splitlines()if l.startswith('{')]
    B=next(Y for Y in rows if Y['seed']==2 and Y['centers']==[0,1,2])
    boxes=B['boxes']
    assert B['lower_cost']==401 and B['laminar']==402
    cell=[v for V in boxes for v in product(*V)]
    assert len(cell)==len(set(cell))==64 and set(cell)==all_words((0,1,2))
    p=D/'seeds/thicken/2x4x4_m26_cr92_cn130_ZT_reduced.json'
    rect=rect_inputs.unpack(p);square=engine.kron(engine.strassen(),engine.strassen())
    assert rect[0]==(2,4,4) and len(rect[1])==26 and len(square[1])==49
    engine.verify(*rect);engine.verify(*square)
    T=[]
    for mask in product(range(2),repeat=3):
        F=[]
        for j in range(3):
            off=sum((mask[k] if j!=k else 0)<<(2-k)for k in range(3))
            F.append(off)
        for U in boxes:
            V=[tuple(2*(i^F[j])+b for i in U[j]for b in range(2))for j in range(3)]
            d=tuple(map(len,V))
            if d==(4,4,4):S=square[1]
            else:
                h=next(h for h in range(3)if rect[0][h:]+rect[0][:h]==d)
                S=[(w,*Z[h:],*Z[:h])for w,*Z in rect[1]]
            for w,*Z in S:
                assert w.denominator==1 and all(v.denominator==1 for A in Z for v in A.values()),"not integer"
                W=[]
                for j,A in enumerate(Z):
                    k=(j+1)%3
                    W.append({16*V[j][i//d[k]]+V[k][i%d[k]]:int(a)for i,a in A.items()})
                T.append((int(w),W))
    assert len(T)==3208
    write(16,T,path)
    print(json.dumps(dict(r=3208,n=16,exact_int_leaves=[26,49],fixture_comparator=8*402,sha256=hashlib.sha256(path.read_bytes()).hexdigest())))

if __name__=="__main__":
    p=ArgumentParser();p.add_argument('out',type=Path);a=p.parse_args();make(a.out)
