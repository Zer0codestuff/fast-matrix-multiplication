"""Intersect atom11's moving projective factors with external exact Smith group spans."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations
import json
import numpy as np
from sympy import Matrix
from flint import nmod_mat
from verify_tensor import read
from packet_313_dirty_nonflip_family import pull,sc,score
from packet_313_dirty_nonflip_contacts import affine,unit3
from packet_313_dirty_nonflip_cross_contacts import coeff

def main():
    H,AA,nnz=pull()
    s,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    dims=tuple(s[k]*s[(k+1)%3] for k in range(3))
    C=set(H['support'])
    old=[defaultdict(list) for _ in range(3)]
    def X(f,n):
        d=dict(f);return [d.get(i,0) for i in range(n)]
    def key(f):
        i,c=f[0];return tuple((a,v if c>0 else -v) for a,v in f)
    for i,(w,*F) in enumerate(T):
        if i not in C:
            for k,f in enumerate(F):old[k][key(f)].append(i)
    A=[]
    for i,R in zip(H['support'],AA):
        for k,r in enumerate(R):
            V=affine(r)
            if not any(w.numer.degree()>0 for w in V.values()):continue
            R0=list(zip(*(coeff(V,i) for i in range(len(r)))))
            X0=Matrix(R0)
            assert X0.rank()==2
            A.append((i,k,X0))
    cnt=Counter();O=[]
    for k,H0 in enumerate(old):
        for group in H0.values():
            if len(group)<2:continue
            for j,a,R in A:
                if a==k:continue
                B=Matrix([X(T[i][1+a],dims[a]) for i in group])
                assert B.rank()==len(group)
                Z=R.col_join(-B)
                # Modular rank in one good prime rejects true contained lines quickly.
                p=65521;arr=[]
                for t in Z:
                    q=Q(t);arr.append(q.numerator*pow(q.denominator,-1,p)%p)
                c=nmod_mat(Z.rows,Z.cols,arr,p)
                if c.rank()==Z.rows:
                    cnt['empty']+=1;continue
                N=Z.T.nullspace()
                if not N:cnt['empty']+=1;continue
                tt=[]
                for u in N:
                    a0,b0=map(Q,u[:2])
                    if not a0:continue
                    t=b0/a0;s0=1+t/2
                    tt.append(dict(t=str(t),Z1_3=unit3(s0) is not None,coefficients=[str(Q(v)/a0) for v in u[2:]]))
                O.append(dict(moving_term=j,contact_axis=a,shared_axis=k,group=group,intersection_dimension=len(N),finite=tt))
                print(O[-1],flush=True)
    Path('packet_313_dirty_nonflip_smith_contacts_result.json').write_text(json.dumps(dict(sha=sha,counts=dict(cnt),intersections=O),indent=2)+'\n')
    print(dict(cnt),flush=True)
if __name__=='__main__':main()
