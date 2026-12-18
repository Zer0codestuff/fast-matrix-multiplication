"""Turn modular non-flip tangents into exact rational families where possible."""
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
import math,json
import numpy as np
from packet_18_multimode_pivot_beam import START as T, ids,sha,physical, norm,score,canonical,raw,coord
from packet_18_tangent_quotient import mod

def prod(*F):return np.einsum('i,j,k->ijk',*F)
def tensor_coeffs(A,V):
    out=[np.zeros(tuple(len(r) for r in A[0]),dtype=np.int64) for _ in range(4)]
    for U,W in zip(A,V):
        for sel in product((0,1),repeat=3):
            out[sum(sel)]+=prod(*[W[i] if z else U[i] for i,z in enumerate(sel)])
    return out

def rational_chart():
    den=math.lcm(*(w.denominator for w,*_ in T));assert den==9
    A=[[np.asarray(z,dtype=np.int64)*(int(den*w) if k==2 else 1) for k,z in enumerate(F)] for w,*F in T]
    return den,A

def pos():
    def block():
        return [(j,k,i) for j,(_, *F) in enumerate(T) for k,f in enumerate(F) for i in range(len(f))
                if k==2 or i!=next(x for x,v in enumerate(f) if v)]
    return block()

def from_entries(V,den,A):
    D=[[np.zeros(len(x),dtype=np.int64) for x in t] for t in A]
    for (j,k,i),v in V:
        D[j][k][i]=(v if v<mod//2 else v-mod)*(den if k==2 else 1)
    return D

def all_q(A,D,den):
    L={Q(i,3**k) for k in range(4) for i in range(-150,151)}
    for U,V in zip(A,D):
        for a,b in zip(U,V):
            for x,y in zip(a,b):
                if y:
                    v=Q(-int(x),int(y));d=v.denominator
                    while d%3==0:d//=3
                    if d==1:L.add(v)
    best=[]
    for t in sorted(L,key=lambda s:(abs(s),s)):
        X=canonical(norm(Q(1,den),[[Q(int(x))+Q(int(y))*t for x,y in zip(a,b)] for a,b in zip(U,V)]) for U,V in zip(A,D))
        s=score(X)
        if not s[-1] and s[:3]<score(T)[:3]:
            best.append(dict(t=str(t),profile=s,terms=[physical(w) for w in X]))
            print('WIN',t,s,flush=True)
            if s[:2]<score(T)[:2]:break
    return best

def main():
    den,A=rational_chart()
    data=json.load(open('packet_18_tangent_quotient_result.json'))['extra_tangent_witnesses_mod_prime']
    Y=[from_entries(V,den,A) for V in data]
    D0=[norm(raw[old][0],[coord[j][i] for j in range(3)]) for i,old in enumerate(ids)]
    oldids=[ids[D0.index(x)] for x in T]
    out=[]
    for k,D in enumerate(Y):
        U=tensor_coeffs(A,D)
        row=dict(direction=k,physical_support=[oldids[j] for j,z in enumerate(D) if any(v.any() for v in z)],
           nonzero_coefficient_counts=[int(np.count_nonzero(t)) for t in U],
           exact_tangent=not U[1].any(),integrable_linear=not any(v.any() for v in U[1:]))
        if row['integrable_linear']:row['candidates']=all_q(A,D,den)
        out.append(row)
        print({k:v for k,v in row.items() if k!='candidates'},flush=True)
    obj=dict(sha=sha,original_ids=ids,coordinates_sorted_ids=oldids,search=out)
    Path('packet_18_exact_infinitesimal_lifts_result.json').write_text(json.dumps(obj,indent=2)+'\n')

if __name__=='__main__':main()
