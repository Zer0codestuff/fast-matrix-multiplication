#!/usr/bin/env python3
"""Certify rank >14 for the selector restriction annihilating the original rational directions, if possible."""
from pathlib import Path
import sys,json,time,gzip,hashlib
from fractions import Fraction as F
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sat-local/vendor'))
from pysat.solvers import Cadical195
from residual_sat import CNF
from prepare_fano_coverage import get
from fractional_term_graph import primitive
from residual_direction_distance import compositions,walsh
from lift_core import xor_words,bits
from find_rank3_completion import system

def profile(r,sc):
    n=len(sc)
    for z in range(n):
        seed=[sc[u]+((sc[u]^((z&u).bit_count()%2))&1) for u in range(1,n)]
        rem=n//2*r-sum(seed)
        if rem<0 or rem%2:continue
        for sl in compositions(rem//2,n-1):
            values=[r]+[r-2*(a+2*b) for a,b in zip(seed,sl)]
            v=walsh(values)
            if v[0] or any(x<0 or x%n for x in v):continue
            yield [x//n for x in v]

def main(name,m):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text())
    X=[[[F(v) for v in m0] for m0 in t] for t in D0['residual_rational_rank16']]
    C=[sum((x&1)<<j for j,x in enumerate(r[m])) for p,r in primitive(X)]
    E=json.loads((D/'residual_direction_distance_verified.json').read_text())
    W=next(x for x in E if x['scheme']==name and x['axis']==m);basis=W['witness_selector_basis'][:]
    U0=[v for v in range(1,256) if all(not (v&w).bit_count()%2 for w in C)]
    for v in U0:
        if len(system(basis+[v]))>len(basis):basis.append(v)
    assert len(basis)==6
    P=list(profile(14,W['witness_slice_ranks_in_basis_order']));assert len(P)==15
    Cs=CNF();V={v:[Cs.new() for _ in range(max(p[v%16] for p in P))] for v in range(1,64) if v%16}
    for l in V.values():
        for a,b in zip(l,l[1:]):Cs.add(-b,a)
    S=[Cs.new() for i in P];Cs.add(*S)
    for i,a in enumerate(S):
        for b in S[:i]:Cs.add(-a,-b)
    for u in range(1,16):
        ls=[v for a,l in V.items() if a%16==u for v in l]
        for j,g in enumerate(S):
            w=P[j][u]
            Cs.add(-g,Cs.tally(ls,w));Cs.add(-g,Cs.NEG(Cs.tally(ls,w+1)))
    ranks=get(name,m)['rank_each_nonzero_slice']
    R={x:ranks[xor_words(basis[i] for i in bits(x))-1] for x in range(1,64)}
    for x in range(16,64):
        L=[b for v,a in V.items() if not (v&x).bit_count()%2 for b in a]
        Cs.add(Cs.NEG(Cs.tally(L,15-R[x])))
    T=D/'proofs';pref=T/f"{name}_axis{m}_restricted_direction_rank14"
    now=time.monotonic()
    with Cadical195(bootstrap_with=Cs.clauses,with_proof=True) as S:
        S.conf_budget(180000);x=S.solve_limited();stats=S.accum_stats()
        out={'source':name,'mode':m,'rank_under_test':14,'profiles_4space':len(P),'enlarged_annihilator_basis':basis,'result':x,'stats':stats,'seconds':time.monotonic()-now}
        if x is False:
            cnf=('p cnf %d %d\n'%(Cs.n,len(Cs.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in Cs.clauses)+'\n').encode()
            drat=('\n'.join(S.get_proof())+'\n').encode()
            pref.with_suffix('.cnf.gz').write_bytes(gzip.compress(cnf,mtime=0));pref.with_suffix('.drat.gz').write_bytes(gzip.compress(drat,mtime=0))
            out.update({'proof_file_prefix':pref.name,'cnf_sha256':hashlib.sha256(cnf).hexdigest(),'drat_sha256':hashlib.sha256(drat).hexdigest()})
        elif x is True:
            M=set(j for j in S.get_model() if j>0);N={v:sum(y in M for y in ls) for v,ls in V.items()}
            assert sum(N.values())==14
            assert all(sum(a for v,a in N.items() if (v&z).bit_count()%2)>=R[z] for z in R)
            out['abstract_direction_multiplicities']={v:n for v,n in N.items() if n}
    (D/(name+f'_axis{m}_restricted_rank14_cover.json')).write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
if __name__=='__main__':
    for n in sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical']:
        for m in range(2):main(n,m)
