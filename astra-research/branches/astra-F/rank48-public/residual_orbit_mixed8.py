#!/usr/bin/env python3
"""Exhaust the 8+4+4 symmetry type; exact quotient join and exact binary verifier."""
from residual_orbit_trace_search import *
import subprocess
def main(name):
    U=json.loads((D/(name+'_residual_8cube.json')).read_text())['residual']
    target=sum((x&1)<<j for j,x in enumerate(U))
    A=[tuple(map(tuple,g['induced'])) for g in json.loads((D/(name+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']]
    tests=json.loads((D/(name+'_residual_orbit_trace_certificates.json')).read_text())['tests']
    out=[]
    chunks=lambda x:[(x>>(64*i))&((1<<64)-1) for i in range(8)]
    for i,r in enumerate(tests):
        if r['subgroup_order']!=8:continue
        H=r['subgroup_ids'];cols=norm_columns(H,A);B=system(cols);P=sorted(B);assert len(P)<=64
        compress=lambda x:sum(((x>>p)&1)<<j for j,p in enumerate(P))
        K=[8,len(P),compress(target),*[compress(x) for x in cols],*chunks(target)]
        K.extend(v for p in P for v in [p,*chunks(B[p][0])])
        K.extend(xor_words(A[h][m][j] for j in bits(v)) for h in H for m in range(3) for v in range(256))
        raw=subprocess.check_output([str(D/'orbit_mixed8_search.run')],input=' '.join(map(str,K))+'\n',text=True)
        ans={'subgroup_test_id':i,'subgroup_ids':H,'exhaustive':True,'scanner_output':raw.splitlines()}
        print(i,raw,flush=True)
        if 'success' in raw:
            S=[tuple(map(int,l.split())) for l in raw.splitlines()[-3:]]
            B=[]
            for x in S:B.extend(set(tuple(xor_words(A[h][m][j] for j in bits(x[m])) for m in range(3)) for h in H))
            assert len(B)==len(set(B))==16
            assert xor_words(rank1(*x,(8,8,8)) for x in B)==target
            ans['exact_residual_rank16_binary_factors']=sorted(B)
            (D/(name+'_exact_border_target16_binary.json')).write_text(json.dumps({'terms':B,'exact_equations':512,'scope':name,'source':'orbit sizes 8+4+4'},indent=2)+'\n')
        out.append(ans)
    (D/(name+'_rank16_orbit_sizes_8_4_4_results.json')).write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
