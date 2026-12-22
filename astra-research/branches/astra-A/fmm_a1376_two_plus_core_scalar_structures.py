"""Find block scalars, structured square pencils and exact rank lower bounds on new two-plus cores."""
import itertools as it,json
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
from fmm_a1360_rectangular_native_scalar_splits import find
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1240_pole_packet_ranks import koszul,commutator

def main():
 H=json.loads(Path('FMM-A1366-two-plus-core-slice-basis-pilot-result.json').read_text())['open'];R=[]
 for idx,O in enumerate(H):
    T=readtensor(O['tensor']);d=O['shape'];S=[];C=list(find(T,d))
    while C and len(S)<10:
        A,B,F=C[0];Z=dict(T)
        for t in it.product(*(A[h]for h in range(3))):
            z=Z.get(t,0)-sp.prod(A[h][t[h]]for h in range(3))
            if z:Z[t]=z
            else:Z.pop(t,None)
        W,J=reductions(Z);e=list(map(len,J));assert e!=d
        r,_=commutator({t:Q(v)for t,v in W.items()},e,25)
        K=[]
        for h in range(3):
            for p in range(1,min(e[h],4)):
                rr,v=koszul({t:Q(v)for t,v in W.items()},e,h,p);r=max(r,rr);K.append([h,p,rr,v])
        print(idx,'after',len(S)+1,e,'LB after split',r,'orig',r+len(S)+1,flush=True)
        S.append(dict(factors={h:{i:str(z)for i,z in v.items()}for h,v in A.items()},rows=[B,F],projection=J,shape=e,lower=r,koszul=K,residual=[[t,str(z)]for t,z in W.items()]))
        T,d=W,e;C=list(find(T,d))
    print(idx,'peeled',len(S),'residual',d,'at target',O['old']-len(S)-1,flush=True)
    R.append(dict(idx=idx,pins=S,indices=O['indices'],shape=d,residual=[[t,str(v)]for t,v in T.items()]))
 with Path('FMM-A1376-two-plus-core-scalar-structures-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
