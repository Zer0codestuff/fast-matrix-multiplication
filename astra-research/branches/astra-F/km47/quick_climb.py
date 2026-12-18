#!/usr/bin/env python3
"""Try a few unrestricted neighboring digit classes before bounded signs exploration."""
from complete_km import *
from random import Random
from collections import Counter
if __name__=='__main__':
    num=int(sys.argv[1]) if len(sys.argv)>1 else 1
    precision=int(sys.argv[3]) if len(sys.argv)>3 else 4
    base=f'km50_candidate{num:03d}'
    F=read(base+'_mod4.json')['terms'];R=read(base+'_mod8_reduced_quadratic.json')
    if R.get('linear_consequence_obstructed'):raise ValueError('obstructed')
    C=[int(x,16) for x in R['parameter_masks']];o=int(R['origin'],16)
    P=Poly(int(R['constant'],16),list(map(lambda x:int(x,16),R['linear'])),[list(map(lambda x:int(x,16),r)) for r in R['quadratic']],R['compressed_equations'])
    s,source,_=get();J0=[tuple(lowwords(f) for f in t) for t in F];J=list(jacobian(J0,s));lin=system(J)
    _,T=full_tensors(F)
    points=list(range(1<<len(C)));stats=Counter()
    for y in points[:int(sys.argv[2]) if len(sys.argv)>2 else 4]:
        if P.value(y):continue
        H=toggle(F,o^xor_words(C[i] for i in bits(y)))
        h=solve(lin,mod8_residual(H,T));assert h is not None
        H=add_digit(H,2,h);residual_t(H,3,T)
        fn=str(home/f'{base}_point{y}')
        result=climb(H,T,3,precision,fn)
        if not result[-1]['success']:continue
        H=json.loads(Path(fn+'_mod16_factors.json').read_text())['terms']
        H=[[[((v+4)%8)-4 for v in f] for f in row] for row in H]
        counts,T=full_tensors(H)
        print('point',y,'errors',sum(a!=b for a,b in zip(counts,T)),'alphabet',sorted(set(v for row in H for f in row for v in f)),flush=True)
        if counts==T:
            assert [tuple(lowwords(f) for f in row) for row in H[:47]]==source
            assert all(not a*b*c for a,b,c in (tuple(lowwords(f) for f in row) for row in H[47:]))
            out={'terms':H,'nonzero':sum(bool(v) for row in H for f in row for v in f),'equations_exact':len(counts),'anchored_seed':'Kauers–Moosbauer ranks 47 mod2','parameter_point':y}
            write('km50_integer_quick_factors.json',out);break
