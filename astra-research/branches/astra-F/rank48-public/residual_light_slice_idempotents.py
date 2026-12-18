#!/usr/bin/env python3
"""Find all commuting-idempotent subspaces in a full-rank normalized contraction pencil."""
from residual_nilpotent_pencil_windows import D,prod,inv
from residual_structure import slices,choose_comb,mat_trans,rank,xor_words
from find_rank3_completion import system,solve
from collections import Counter
import itertools,json,sys,math
def binary_span(S):
    K={0}
    for v in S:K|={x^v for x in K}
    return K
def eval(A,x):
    return sum(((a&x).bit_count()%2)<<j for j,a in enumerate(A))
def idempotents(name,light):
    X=json.loads((D/(name+'_residual_8cube.json')).read_text());R=[v%2 for v in X['residual']]
    S=slices(R,2);I=choose_comb(S,light);assert rank(I)==8
    I0=inv(I);E={x:prod(choose_comb(S,x),I0) for x in range(256)}
    V={x for x,M in E.items() if prod(M,M)==M};assert 0 in V and light in V
    A=sorted({min(x,x^light) for x in V if x not in (0,light)})
    assert len(V)==2*(len(A)+1)
    K3=set();K4=set();Max=set();edge=Counter()
    for a,b in itertools.combinations(A,2):
        if (a^b) not in V:continue
        P=tuple(sorted(binary_span((a,b,light))))
        K3.add(P)
    for K in K3:
        for a in A:
            if a in K or any((a^b) not in V for b in K):continue
            K4.add(tuple(sorted(binary_span(list(K)+[a]))))
    def components(K):
        Z=system(K);B=[v for v,a in Z.values()]
        D0={}
        for i in range(1,256):
            h=[]
            for q in B:
                y=eval(E[q],i)
                if y==i:h.append(1)
                elif y==0:h.append(0)
                else:break
            else:D0.setdefault(tuple(h),[]).append(i)
        ds=sorted(rank(v) for v in D0.values())
        assert sum(ds)==8
        num=math.prod(math.prod((1<<d)-(1<<i) for i in range(d))//math.factorial(d) for d in ds)
        return B,D0,ds,num
    hist=Counter();out=[]
    for level,L in ((2,sorted(tuple(sorted(binary_span([a,light]))) for a in A)),(3,sorted(K3)),(4,sorted(K4))):
        for K in L:
            b,C,ds,n=components(K);hist[level,tuple(ds)]+=1
            out.append({'dimension':level,'masks':K,'generators':b,'eigenspace_dims':ds,
                'eigenspaces':[v for v in C.values()],'compatible_octads':n})
    print('light',light,'idempotents',len(V),'history of eigenspaces',hist,flush=True)
    print('light',light,'K3/K4 potential total octads',sum(t['compatible_octads'] for t in out if t['dimension']>=3),flush=True)
    O={'light_mask':light,'idempotent_masks':sorted(V),'counts_by_eigenspace':[[k,list(d),v] for (k,d),v in sorted(hist.items())],
        'idempotent_subspaces':out}
    (D/(name+'_idempotent_light_'+str(light)+'.json')).write_text(json.dumps(O,separators=(',',':'))+'\n')
    return O
if __name__=='__main__':
    for x in map(int,sys.argv[2:] or ['4','7']):idempotents(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',x)
