"""Linear nullity tests for residual after removing five or six required pair-pinned products."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1336_common_line_substitution import square_slices
from fmm_a1334_independent_spectral_pin_replay import readtensor

def mat(A):return sp.Matrix(list(A))
def kernel(A,B,n=9):
 E=sp.Matrix.hstack(*A,*B)
 r=len(A);P=[]
 for v in E.nullspace():
    if any(v[r:]):P.append(sp.Matrix(v[r:]))
 return sp.Matrix.hstack(*P).columnspace()if P else []

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];D=H['shape'];X=readtensor(H['residual'])
 R=tables();I=[];E=[]
 for h in range(3):
    for i,(u,g,v)in enumerate(R[h]):
        j=[k for k,t in enumerate(R[g])if t[0]==v]
        if h<g:
            I.append(((h,i),(g,j[0])));E.append({h:sp.Matrix(u),g:sp.Matrix(v)})
 Q=[]
 for absent in [-1,*range(6)]:
    A=[i for i in range(6)if i!=absent];need=len(A)-4;B=[]
    for h in range(3):
        F=square_slices(X,D,h);b,c=(h+1)%3,(h+2)%3
        W=[]
        for i in A:
            S=E[i]
            if h not in S:W.append(mat(S[b]*S[c].T))
            elif b in S:W.extend(mat(S[b]*sp.eye(9)[j,:])for j in range(9))
            else:W.extend(mat(sp.eye(9)[:,j]*S[c].T)for j in range(9))
        N=kernel(W,[mat(M)for M in F])
        B.append(dict(h=h,space=[[str(z)for z in v]for v in N],need=need))
    print('absent',absent,'needs',need,'preimage dimensions',[len(V['space'])for V in B],flush=True)
    Q.append(dict(absent=absent,spaces=B))
 with Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').open('x')as file:json.dump(dict(edges=I,classes=Q),file,indent=2)
if __name__=='__main__':main()
