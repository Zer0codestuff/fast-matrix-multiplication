"""Exact rational witness for the stronger one-level diagonal Gram bound.

The optimization over real weighting has infimum 4+4 sqrt(2). This verifier
does not use irrational arithmetic and checks slightly outward-ranked rational
constants directly on the two forms.
"""
from signed import *
def verify():
    T,n=strassen();U,V,W=T;brent(T,n)
    # Choose λ for the 1-by-2 pair and its reciprocal for 2-by-1;
    # all remaining rank terms get λ=1. This is valid for both heavy digits.
    eps=Q(70,99);lam=[Q(1),eps,1/eps,1/eps,eps,Q(1),Q(1)]
    o=[]
    for g in range(4):
        both=[]
        for k,M in enumerate((U,V)):
            m=[[Q(0)]*4 for _ in range(4)];A=[Q(0)]*4
            for r,F in enumerate(M):
                a=lam[r] if k==0 else 1/lam[r]
                c=abs(W[r][g])*a
                for i,x in sparse(F):
                    A[i]+=c*abs(x)*sum(map(abs,F))
                    for j,y in sparse(F):m[i][j]+=c*x*y
            y=[m[i][i] for i in range(4)]
            edges=[(i,j,m[i][j]) for i,j in itertools.combinations(range(4),2) if m[i][j]]
            if g in (0,3):
                assert len(edges)==3 and math.prod(v for i,j,v in edges)<0
                # Choose a rational rank-one complement by anchoring a coordinate
                # corresponding to |H_ij|=y rather than performing square roots.
                a,b,value=min(edges,key=lambda z:abs(z[2]));s=abs(value);assert s==eps
                r=[-m[a][i]/s if i!=a else Q(1) for i in range(4)]
                for i in range(4):
                    for j in range(4):
                        if i!=j:assert s*r[i]*r[j]==-m[i][j]
                    y[i]+=s*r[i]**2
            else:
                for i,j,z in edges:y[i]+=abs(z);y[j]+=abs(z)
            both.append({'trace':Qlist(sum(y)),'abs_gram_ratio_max':Qlist(max(x/d for x,d in zip(A,y) if d))})
        o.append(both)
    mx=max(Q(*x[0]['trace'])*Q(*x[1]['trace']) for x in o)
    beta=4+2/eps+4*eps;assert beta*beta==mx and beta<Q(9656855,1000000)
    return {'beta':Qlist(beta),'per_output':o,'max_left_K_square':Qlist(max(Q(*r[0]['abs_gram_ratio_max'])for r in o)),
            'max_right_K_square':Qlist(max(Q(*r[1]['abs_gram_ratio_max'])for r in o))}
if __name__=='__main__':
    d=verify();f=P/'strassen_optimal_diagonal.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==d
    else:f.write_text(json.dumps(d,indent=2)+'\n')
    print(d)
