from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f316-replay'))
from check_signed_DPS_atom_and_twirl import load,norm

b=Q(251,192) # stability base per DPS depth / sqrt(2)
gain=Q(6,5)
mult=Counter({Q(3,5):8,Q(6,5):28,Q(2):12}) # guarded atom / sqrt(2)

def frame_means(T):
    A=[Q()]*4; M=Counter()
    for u,v,w in T:
        ua,va=norm(u),norm(v); L=Q()
        for i,j in product(range(4),repeat=2):
            x=w[4*j+i]
            if not x:continue
            lam={Q(1,2):Q(1,2),Q(2):Q(1),Q(8):Q(2)}[ua*va*x*x]
            e=sum(u[4*i+k]**2 for k in range(4))/ua
            f=sum(v[4*k+j]**2 for k in range(4))/va
            r=Q(1) if e==f else (gain if e<f else 1/gain)
            terms=(lam*r*e,lam*r*(1-e)/3,lam*f/r,lam*(1-f)/r/3)
            for k,t in enumerate(terms):A[k]+=t/64
            L=max(L,lam*r,lam/r)
        M[L]+=1
    assert A==[b,Q(175,192),b,Q(175,192)] and M==mult
    return list(map(str,A))

def school_book():
    T=[]
    for i,k,j in product(range(4),repeat=3):
        vec=lambda l: [int(q==l)for q in range(16)]
        T.append((vec(4*i+k),vec(4*k+j),vec(4*j+i)))
    for i,j,k in product(range(16),repeat=3):
        assert sum(u[i]*v[j]*w[k]for u,v,w in T)==int(i%4==j//4 and j%4==k//4 and k%4==i//4)
    for x in range(16):
        for leg in range(2):
            ss=[u[leg] for u in T if u[2][x]]
            assert len(ss)==4 and len(set(tuple(z)for z in ss))==4
    return 4096

def exact_cost_and_paths(L):
    # h = c*sqrt(2)^p. Cooldown = number of mandatory schoolbook levels
    # remaining after first level of a two-level burst.
    s={(Q(1,8),0,0):1}
    counts=[]; maxes=[]
    for l in range(1,L+1):
        z=defaultdict(int)
        for (c,p,cool),m in s.items():
            above=c*c*2**p>=1
            if cool or above:
                z[c*2**p/(2*b),1-p,int(above and not cool)]+=64*m
            else:
                for lam,x in mult.items():z[c*lam/b,p,0]+=x*m
        s=z
        paths=sum(s.values())
        assert 48**l<=paths and paths*2<=3*48**l
        mx=max(c*c*2**p for c,p,_ in s)
        assert mx<=Q(2,b)**2
        if l in (1,2,4,8,16,24,32):counts.append([l,paths,len(s)]);maxes.append([l,str(mx)])
    return counts,maxes

def main():
    vals=frame_means(load())
    sb=school_book()
    q=1/b**3
    burst=Q(16,9)
    assert Q(13,10)<b and burst*q<1
    C=1+(burst-1)/8/(1-burst*q)
    assert C<Q(3,2) and 3700*2**17+31000<2**34
    counts,maxes=exact_cost_and_paths(32)
    print(json.dumps(dict(status='PASS',base_quaternary_div_sqrt2=str(b),mean_diagonals_div_sqrt2=vals,
                          per_term_guarded_atoms_div_sqrt2={str(x):m for x,m in mult.items()},
                          expected_DPS_guard_per_step_div_sqrt2='13/10',uniform_arithmetic_factor_cap=str(C),
                          burst_cost_factor=str(burst),return_probability_cap=str(q),
                          schoolbook_Brent=sb,selected_exact_counts=counts,max_h_squared=maxes),indent=2))
if __name__=='__main__':main()
