"""Normalize the complete fixed-W tangent to an integer coefficient lattice basis."""
from fmm_a254_native313_fixed_output_full_rational_tangent import *
import math,hashlib

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('tangent',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.tangent.read_bytes());G=Z['local_fixed_W_orbit_support_generators'];n=len(G);N=[[0]*n for _ in range(38*(49+63))];
 for i,d in enumerate(G):
    for j,u in d:N[j][i]=u
 Q=[j for j,v in enumerate(N) if any(v)];P=[];B={};p0=65521
 for j in sorted(Q,key=lambda i:(sum(bool(x) for x in N[i]),max(map(abs,N[i])),sum(map(abs,N[i])),i)):
    w={i:x%p0 for i,x in enumerate(N[j]) if x%p0}
    while w:
        h=min(w)
        if h not in B:
           u=pow(w[h],-1,p0);B[h]={i:x*u%p0 for i,x in w.items()};P.append(j);break
        c=w[h]
        for i,v in B[h].items():
           q=(w.get(i,0)-c*v)%p0
           if q:w[i]=q
           elif i in w:del w[i]
    if len(P)==n:break
 assert len(P)==n==55
 C=fmpz_mat([N[j] for j in P]).transpose();E=fmpz_mat([N[j] for j in Q]).transpose();Z0=C.solve(E);L=[[] for _ in range(n)];W=[]
 for i,j in enumerate(Q):
    R=[]
    for k in range(n):
        c=Z0[k,i];assert int(c.denominator)==1;x=int(c.numerator)
        if x:R.append((k,x));L[k].append((j,x))
    assert all(sum(x*N[P[k]][u] for k,x in R)==N[j][u] for u in range(n));W.append([j,R])
 d0={j:i for i,j in enumerate(P)}
 for i,V in enumerate(L):assert [(d0[j],x) for j,x in V if j in d0]==[(i,1)]
 def loc(k):return (0,275+k//49,k%49) if k<38*49 else (1,275+(k-38*49)//63,(k-38*49)%63)
 with a.out.open('x') as q:json.dump(dict(source_tangent=a.tangent.name,source_tangent_SHA256=hashlib.sha256(a.tangent.read_bytes()).hexdigest(),
     modes=['u','v'],base_in_fixed_W_affine_space='FMM-A226-native313-eight-even-gauges-EXACT.json',alternative_base_in_same_space='FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json',
     active_native_product_indices=[275,313],ambient_num_coefficients=len(N),mode_offsets=[0,38*49],flatten_order='mode-major, local product-major, factor coordinate-major',
     pivot_raw_indices=P,pivot_product_coordinates=[loc(i) for i in P],integer_lattice_generators=L,raw_coefficient_from_pivots=W,
     proof='The 55 pivot raw-coordinate restriction is the identity on the listed directions. Every raw coordinate is an integer linear function of these parameters, so this is the saturated integer lattice, not just a Q spanning basis.'),q,indent=2);q.write('\n')
 print(dict(pivots=len(P),affected=len(W),integral=True),flush=True)
if __name__=='__main__':main()
