#!/usr/bin/env python3
"""Try to lift an explicit small matrix-multiplication tensor algorithm as fixed terms."""
from residual_involution_sat import *
from find_rank3_completion import system,solve
from residual_structure import mat_trans,mix
def mask_action(A,x):
    return xor_words(A[j] for j in bits(x))
def glyphs():
    a=[9,12,1,8,3,5,10];b=[9,1,10,5,8,3,12];c=[9,12,10,5,3,8,1]
    # M6=(c+a)(e+f); M7=(b+d)(g+h).
    b[5]=3;b[6]=12
    return list(zip(a,b,c))
def matmul_out2():
    return sum(1<<(16*(2*i+j)+4*(2*j+k)+(2*i+k)) for i,j,k in itertools.product(range(2),repeat=3))
def inv(A):
    L=system(A)
    return [solve(L,1<<i) for i in range(len(A))]
if __name__=='__main__':
    scheme='4x4x4_48_201'
    X=json.loads((D/(scheme+'_residual_8cube.json')).read_text())['residual'];T=[x&1 for x in X]
    G=[tuple(map(tuple,r['induced'])) for r in json.loads((D/(scheme+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']]
    J=json.loads((D/(scheme+'_residual_orbit_trace_certificates.json')).read_text())['tests']
    idx,q=next((i,q) for i,q in enumerate(J) if q['subgroup_order']==2 and not q['target_in_trace_image'])
    H=[G[h] for h in q['subgroup_ids']];g=next(k for k in H if any(v!=tuple(1<<j for j in range(8)) for v in k))
    R=json.loads((D/'exceptional_involution_M2_isotopy.json').read_text())
    y=[inv(mat_trans(R['left_input_basis_cols'],4)),inv(mat_trans(R['right_input_basis_cols'],4)),inv(R['output_coordinate_cols'])]
    Ttarget=sum(x<<i for i,x in enumerate(json.loads((D/'exceptional_involution_Tate_4cube.json').read_text())['bits']))
    naive=[(1<<(2*i+j),1<<(2*j+k),1<<(2*i+k)) for i,j,k in itertools.product(range(2),repeat=3)]
    def unfold(Q):
        assert xor_words(rank1(*x,(4,4,4)) for x in Q)==matmul_out2()
        Z=[tuple(mask_action(y[m],a[m]) for m in range(3)) for a in Q]
        assert xor_words(rank1(*x,(4,4,4)) for x in Z)==Ttarget
        return [tuple((a,4) for a in t) for t in Z]
    S=unfold(glyphs());N=unfold(naive)
    cases=[(16,8,'naive8',N),(15,7,'Strassen7',S)]
    for z in range(3):
        e=tuple((0 if j==z else None,4) for j in range(3))
        cases.append((16,8,f'Strassen7+kernel{z}',S+[e]))
    out=[]
    for n,f,s,Y in cases:
        r=solve_case(scheme,idx,n,f,100000,T,g,Y);r['quotient_decomposition']=s;out.append(r);print(r,flush=True)
        if r['result'] is True:
            (D/(scheme+'_exceptional_involution_Tate_lift_exact.json')).write_text(json.dumps(r,indent=2)+'\n');break
    (D/(scheme+'_exceptional_involution_Tate_lift_results.json')).write_text(json.dumps(out,indent=2)+'\n')
