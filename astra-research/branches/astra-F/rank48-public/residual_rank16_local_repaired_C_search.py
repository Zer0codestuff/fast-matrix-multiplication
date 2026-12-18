#!/usr/bin/env python3
from residual_rank16_fixed_C_code import *
from residual_rank16_fixed_C_code import main as full
from residual_structure import mix,mat_trans
from find_rank3_completion import system,solve
from pathlib import Path
import itertools,json,sys
def inv(A):
    S=system(A)
    return [solve(S,1<<i) for i in range(len(A))]
def main(n,light,budget):
    G=json.loads((D/(n+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']
    P=[]
    for g in G:
        A=g['induced'][2];dual=mat_trans(inv(A))
        if mix(dual,light)==light:P.append(A)
    assert len(P) in (4,48)
    Q=set()
    f=D/f'residual_C_code_local_repair_201_{light}.log'
    for l in f.read_text().splitlines():
        if not l.startswith('candidate '):continue
        X=list(map(int,l.split()[1:]))
        S=min(tuple(sorted(mix(a,m) for m in X)) for a in P)
        Q.add(S)
    print('light',light,'stabilizer',len(P),'inequivalent C candidates',len(Q),flush=True)
    F=D/'fixed-code-candidates';F.mkdir(exist_ok=True)
    for i,X in enumerate(sorted(Q)):
        p=F/(n+'_local_C_repair_light'+str(light)+'_'+str(i)+'.json')
        p.write_text(json.dumps({'masks':X,'condition':'local C repair and all necessary cuts'},separators=(',',':'))+'\n')
        check0=Path(str(D/(p.stem+'_full_AB_cadical'))+'.json')
        if check0.exists() and json.loads(check0.read_text())['result'] is False:continue
        full(n,p,light,-budget)
        pos=D/(n+'_residual_rank16_binary_verified_fixed_C_code.json')
        if pos.exists():
            print('CONFIRMED hit',pos,flush=True)
            return
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
