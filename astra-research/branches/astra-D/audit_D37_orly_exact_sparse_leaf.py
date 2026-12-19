"""Independent exact condensed Brent replay for CC-BY Orly sparse explicit leaves."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from hashlib import sha256
from math import lcm
import json,sys,time
from flint import fmpz_mat

def leaf(path):
 raw=path.read_bytes();J=json.loads(raw);a,b,c=J['n'];r=J['m'];dim=(a*b,b*c,c*a)
 E=[]
 for i,key in enumerate(('u_sparse','v_sparse','w_sparse')):
    K=J[key];A=[[]for _ in range(r)]
    for j,S in K.items():
       p=int(j);assert 0<=p<r and len(S['i'])==len(S['c'])
       assert len(set(S['i']))==len(S['i'])
       for x,y in zip(S['i'],S['c'],strict=True):
          assert isinstance(x,int)and 0<=x<dim[i]
          g=F(y)if i==2 else int(y)
          assert g!=0 and (i==2 or g==y)
          A[p].append((x,g))
    assert all(A);E.append(A)
 return (a,b,c),E,sha256(raw).hexdigest()

def verify(path):
 t=time.perf_counter();(a,b,c),E,hash0=leaf(path);u,v,w=E
 E1=defaultdict(list)
 for r,W in enumerate(w):
   for j,w0 in W:E1[j].append((r,w0))
 largest=0;products=0
 for h in range(a*c):
    K=E1[h];assert K;d=lcm(*(q.denominator for r,q in K));largest=max(largest,d.bit_length())
    A=fmpz_mat(a*b,len(K));B=fmpz_mat(len(K),b*c)
    for i,(r,z)in enumerate(K):
       val=int(z*d);assert F(val,d)==z
       for j,v0 in u[r]:A[j,i]=v0*val
       for j,v0 in v[r]:B[i,j]=v0
    M=A*B;k,i=divmod(h,a)
    for j0,row in enumerate(M.tolist()):
       for j1,q in enumerate(row):
          ii,l=divmod(j0,b);m,kk=divmod(j1,c)
          assert q==(d if ii==i and kk==k and m==l else 0),(path.name,h,j0,j1,q)
    products+=len(K)
 out=dict(shape=(a,b,c),rank=len(w),violations=0,all_brent_coefficients=a*b*c*a*b*c,per_output_clearing_max_bits=largest,sha256=hash0,output_slices=a*c,scalar_slice_operands=products,source_path=path.name,seconds=time.perf_counter()-t)
 print(out,flush=True);return out
if __name__=='__main__':
 O=[]
 for f in map(Path,sys.argv[2:]):
    O.append(verify(f));Path(sys.argv[1]).write_text(json.dumps(O,indent=2)+'\n')
