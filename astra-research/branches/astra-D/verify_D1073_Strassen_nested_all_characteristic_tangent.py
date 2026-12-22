#!/usr/bin/env python3
"""The three tangent-image spaces for Strassen have characteristic-independent ranks."""
from pathlib import Path
from itertools import combinations
import numpy as np,json,hashlib
from flint import fmpz_mat
from verify_D873_DPS48_full_tangent import mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
def foo(M,p=2):
 Z,n=mod(M%p,p).rref()
 A=[next(i for i in range(M.shape[1])if Z[j,i])for j in range(n)]
 Z,n0=mod(M[:,A].T%p,p).rref();assert n==n0
 B=[next(i for i in range(M.shape[0])if Z[j,i])for j in range(n)]
 T=fmpz_mat(M[np.ix_(B,A)].tolist())
 det=int(T.det());assert abs(det)==1,(n,det)
 assert fmpz_mat(M.tolist()).rank()==n
 return dict(order=n,unit_determinant=det,rows=B,columns=A)
def main():
 _,J=standard();M=J.reshape(7,3,4,64).transpose(1,0,2,3).reshape(3,28,64)
 A,B,C=M
 Z=np.zeros_like(A)
 both=np.concatenate((np.concatenate((A,A),axis=1),np.concatenate((-B,Z),axis=1),np.concatenate((Z,-C),axis=1)),axis=0)
 T=[foo(X)for X in [*M,*[np.concatenate((M[a],M[b]))for a,b in combinations(range(3),2)],np.concatenate(M),both]]
 assert [x['order']for x in T]==[28,28,28,46,46,46,61,77]
 F=Path('verify-D1073-Strassen-nested-exact-tangent-all-characteristics.json')
 s=json.dumps(dict(base_ranks=T,base_tangent=23,nested_exact_formula='3*10^h-7^h',all_characteristics=True),indent=2)+'\n';F.write_text(s)
 print(F,hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
