#!/usr/bin/env python3
"""Exhaustive exact rank4 / invertible nilpotent slice configurations over F2."""
from residual_structure import slices,choose_comb,mat_trans,mapx,rank,xor_words
from find_rank3_completion import system,solve
from pathlib import Path
from collections import Counter,defaultdict
import itertools,json,sys
D=Path(__file__).resolve().parent
def prod(A,B):return [xor_words(B[i] for i in range(len(B)) if x>>i&1) for x in A]
def inv(A):
    B=system(A)
    return [solve(B,1<<i) for i in range(len(A))]
def wt(a,b):return (a&b).bit_count()%2
def orbits_rows(R0):
    U=[]
    for a in range(3):
        F=slices(R0,a)
        M={i:choose_comb(F,i) for i in range(1,256)}
        rr={i:rank(m) for i,m in M.items()}
        J={i:inv(m) for i,m in M.items() if rr[i]==8}
        Z={c:[] for c,rc in rr.items() if rc==4}
        for c in Z:
            for z,k in J.items():
                if not any(prod(prod(M[c],k),M[c])):Z[c].append(z)
        info={}
        print('axis',a,'rank4 windows count profiles',Counter(len(v) for v in Z.values()),flush=True)
        for c,K in Z.items():
            assert all((z^c) in K for z in K)
            S=sorted(z for z in K if z<z^c)
            if not S:continue
            if len(S)!=len(K)//2:raise ValueError
            h={x:sum(wt(x,y) for y in S) for x in range(1,256) if not wt(x,c)}
            P=max(h.values());lb={}
            for r in (14,15,16):
                # If m>=12 the per-window lower bound is zero, else compare exactly.
                lb[r]=min(m for m in range(4,r+1) if P*(r-m)>=len(S)*(12-m))
            info[c]={'masks_s_mod_c':S,'max_activation_of_a_single_inactive_factor':P,
                     'per_c_active_minimum_based_on_max_weight':lb,
                     'factor_activation_histogram':dict(Counter(h.values())),
                     'small_3Fano_K_count':sum((x^y) in set(S) or (x^y^c) in set(S) for x,y in itertools.combinations(S,2))//3}
        print('axis',a,'bounds rank16 hist',Counter(c['per_c_active_minimum_based_on_max_weight'][16] for c in info.values()),flush=True)
        print('axis',a,'bound maxima',[(c,inf) for c,inf in info.items() if inf['per_c_active_minimum_based_on_max_weight'][16]>=5][:5],flush=True)
        U.append(info)
    return U
def main(name):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())['residual']
    U=orbits_rows([v%2 for v in R])
    B=U[2][160]['masks_s_mod_c']
    assert all(min(x,x^160) in B for x in (127,4))
    (D/(name+'_residual_nilpotent_pencil_windows.json')).write_text(json.dumps(U,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
