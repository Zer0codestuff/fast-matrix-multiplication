"""Exact small Taylor separator audit and rational verifications of finite rank bounds."""
from itertools import product
from math import comb, log
from pathlib import Path
from random import Random
import json
from grouped_grid_audit import p,grideval,vec_eval,F,iroot
from finite_packing_optimizer import ln

def polycoef(z,axis,origin,k):
    g=[1]
    for t in axis:
        if t!=z:
            h=[0]*(len(g)+1)
            inv=pow((z-t)%p,-1,p)
            for i,v in enumerate(g):h[i]=(h[i]+v*(origin-t)*inv)%p;h[i+1]=(h[i+1]+v*inv)%p
            g=h
    return g[k]

def taylor_weights(origin,v,axes):
    return [reducep(s) for s in product(*(tuple(polycoef(z,axis,i,k) for z in axis) for i,k,axis in zip(origin,v,axes)))]

def reducep(seq):
    val=1
    for u in seq:val=val*u%p
    return val

def pilot(M,L,qs,seed):
    rn=Random(seed)
    axes=[tuple(range(q)) for q in qs];grid=list(product(*axes));Q=len(grid)
    axes2=[tuple(range(2*q-1)) for q in qs];grid2=list(product(*axes2));beta=len(grid2)
    assert Q>=M
    S=tuple(v for v in grid if sum(v)==sum(q-1 for q in qs)//2)
    assert len(S)==max(sum(sum(v)==j for v in grid) for j in range(1+sum(q-1 for q in qs)))
    labels=[i for i in range(M) for l in range(L)]
    A=[tuple(rn.randrange(p) for _ in range(2)) for _ in range(M)]+[(0,0)]*(Q-M)
    B=[[tuple(rn.randrange(p) for _ in range(2)) for _ in S] for i in labels]
    computed=[]
    for x in grid2:
        a=vec_eval(grideval(x,axes),A)
        z={i:[reducep(pow((xj-ij)%p,vj,p) for xj,ij,vj in zip(x,grid[i],v)) for v in S] for i in range(M)}
        computed.append([F(i,a,vec_eval(z[i],bs)) for i,bs in zip(labels,B)])
    checks=0
    for B0,Z,i in zip(B,zip(*computed),labels):
        for v,b in zip(S,B0):
            assert vec_eval(taylor_weights(grid[i],v,axes2),Z)==F(i,A[i],b)
            checks+=1
    return dict(M=M,L=L,axes=qs,seed=seed,checked_output_blocks=checks,calls=beta,antichain=len(S))

def params(c,d,j):
    h=(d+1)//(c+2); M=comb(d,h)**2; L=(c+1)**(2*(d-h)); u=c**(2*d)
    q=iroot(M,j); e=j*(q-1)//2
    G=sum((-1)**i*comb(j,i)*comb(e-i*q+j-1,j-1) for i in range(e//q+1))
    assert G>=1; J=L*G;beta=(2*q-1)**j
    Gamma=(beta**3+M**3-1)//M**3;R=(J//u)**2
    return M,J,G,q,Gamma,R

def optimize(tau):
    best=None
    for c in range(4,51):
        for d in sorted(set([c,2*c,4*c,c*c,2*c*c,4*c*c,8*c*c,c**3,min(3*c**3,50000)])):
            for j in [1,2,3,4,5,6,8,10,12,16,24,32]:
                M,J,G,q,Gamma,R=params(c,d,j)
                if R<2:continue
                lj,lr,lm,lg=map(log,(J,R,M,Gamma));s=tau*lr-2*lg
                if s<=6*d*log(1+3/(c-1)):continue
                ell=1
                for k in range(1,5001):
                    V=2*lj+k*lr
                    if best and V>=best[0]:break
                    ell+=(3*ell-1+c-2)//(c-1)
                    Mgap=k*s+(2*tau-6)*lj-3*lm-6*d*log(2*ell-1)
                    if Mgap>0:
                        best=(V,c,d,j,k,ell);break
    return best

def cert(z,a,b):
    V,c,d,j,k,ell=z
    M,J,G,q,Gamma,R=params(c,d,j)
    left=a*(2*ln(J)[0]+k*ln(R)[0]);right=b*(3*ln(M)[1]+2*k*ln(Gamma)[1]+6*ln(J)[1]+6*d*ln(2*ell-1)[1]);gap=left-right
    assert gap>0
    return dict(tau=f'{a}/{b}', c=c,d=d,axes=j,rounds=k, log2_V=V/log(2), log2_G=log(G,2), log2_q=log(q,2), margin=float(gap), margin_bound_num_hex=hex(gap.numerator),margin_bound_den_hex=hex(gap.denominator))

if __name__=='__main__':
    result={'modulus':p,'separation':[pilot(M,L,q,s) for M,L,q in [(4,9,(4,)),(4,9,(2,2)),(4,9,(2,3)),(3,3,(2,2,2)),(1,9,())] for s in range(4)],'finite':[]}
    print('Taylor verified blocks',sum(t['checked_output_blocks'] for t in result['separation']),flush=True)
    for a,b in [(5,2),(12,5),(23,10)]:
        z=optimize(a/b)
        if z:
            r=cert(z,a,b);result['finite'].append(r)
            print(a,b,{k:v for k,v in r.items() if not k.endswith('_hex')},flush=True)
    with (Path(__file__).parent/'C-FMM-09-audit.json').open('x') as out:json.dump(result,out,indent=2);out.write('\n')
