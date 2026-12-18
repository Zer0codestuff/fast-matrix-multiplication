#!/usr/bin/env python3
from residual_light_slice_idempotents import *
def main(name,light,dd):
    X=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[v%2 for v in X['residual']]
    print(*[sum(Q[64*i+8*j+k]<<(8*i+j) for i in range(8) for j in range(8)) for k in range(8)])
    S=slices(Q,2);I=choose_comb(S,light)
    M=json.loads((D/(name+'_idempotent_light_'+str(light)+'.json')).read_text())
    seen=set()
    for r in M['idempotent_subspaces']:
        if r['dimension']!=dd:continue
        L=[[q for q in itertools.combinations(U,rank(U)) if rank(q)==len(q)] for U in r['eigenspaces']]
        for Z in itertools.product(*L):
            A=tuple(sorted(itertools.chain(*Z)))
            if A in seen:continue
            seen.add(A);assert rank(A)==8
            T=system(A)
            C=[solve(T,v) for v in mat_trans(I)]
            B=[sum(((a>>j)&1)<<i for i,a in enumerate(C)) for j in range(8)]
            assert [xor_words(B[i] for i,a in enumerate(A) if a>>j&1) for j in range(8)]==I
            print(light,*A,*B)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
