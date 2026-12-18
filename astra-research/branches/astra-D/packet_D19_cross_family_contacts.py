"""Exact projective contacts between #561 and independently integrated disjoint packets."""
from itertools import product,combinations
from fractions import Fraction as Q
from pathlib import Path
from collections import defaultdict,Counter
import json
from audit_F_DPS201_reparam_local_diagonal import K,u,ff,zero,one
from packet_313_dirty_nonflip_contacts import affine,common_zero,unit3
from packet_313_dirty_nonflip_cross_contacts import coeff
from packet_313_dirty_nonflip_family import sc,score

def pvector(r):
    D=None
    for v in r:
        if v:D=v.denom if D is None else D.lcm(v.denom)
    W=[v*K(D) for v in r];p=None
    for v in W:
        if v:p=v.numer if p is None else p.gcd(v.numer)
    return [v/K(p) for v in W]
def ev(v,z):
    a=K.domain.convert(Q(z))
    return Q(str(v.numer.evaluate(0,a)/v.denom.evaluate(0,a)))
def get(path):
    D=json.load(open(path))
    return D,[[[ff(v) for v in r] for r in t] for t in D['factors']]
def main():
    H,S=get('packet_313_full_tangent_local_561_rational_result.json')
    X=[]
    for i,T in zip(H['support'],S):
        for k,r in enumerate(T):
            V=affine(r)
            if not any(w.numer.degree()>0 for w in V.values()):continue
            f,g=list(zip(*(coeff(V,i) for i in range(len(r)))))
            o=next(((a,b) for a,b in combinations(range(len(r)),2) if f[a]*g[b]!=f[b]*g[a]),None)
            assert o is not None
            X.append((i,k,f,g,o))
    counts=Counter();out=[]
    for j in [351,283,591,575,705,702,703,704]:
        path=f'packet_313_full_tangent_local_{j}_rational_result.json'
        if not Path(path).exists():continue
        D,H0=get(path)
        assert not(set(H['support'])&set(D['support']))
        Y=[(i,k,pvector(r)) for i,T in zip(D['support'],H0) for k,r in enumerate(T)]
        for t,k,f,g,(a,b) in X:
            delta=K(f[a]*g[b]-f[b]*g[a])
            for s,l,z in Y:
                if k!=l or not any(w.numer.degree()>0 for w in z if w):continue
                counts[j]+=1
                A=(z[a]*K(g[b])-z[b]*K(g[a]))/delta
                B=(K(f[a])*z[b]-K(f[b])*z[a])/delta
                u0=[c-K(a0)*A-K(b0)*B for c,a0,b0 in zip(z,f,g)]
                rt=common_zero(u0)
                if rt is None:
                    print('contained projective curve',j,t,s,k,flush=True)
                    out.append(dict(vector=j,first=t,second=s,axis=k,contained=True,parameter_relation=str((B/A).as_expr()) if A else 'infinity'))
                    continue
                for v in rt:
                    x,y=ev(A,v),ev(B,v)
                    if not x:continue
                    p0=y/x
                    ss=1-p0/4
                    f0=sc(S,p0);f1=sc(H0,v)
                    s0=score(f0)[0] if f0 else None;s1=score(f1)[0] if f1 else None
                    row=dict(vector=j,first=t,second=s,axis=k,t561=str(p0),t_other=str(v),p561_unit=unit3(ss) is not None,profile561=s0,profile_other=s1)
                    out.append(row);print(row,flush=True)
    Path('packet_D19_cross_family_contacts_result.json').write_text(json.dumps(dict(directional_comparisons=dict(counts),contacts=out),indent=2)+'\n')
    print(dict(counts),flush=True)
if __name__=='__main__':main()
