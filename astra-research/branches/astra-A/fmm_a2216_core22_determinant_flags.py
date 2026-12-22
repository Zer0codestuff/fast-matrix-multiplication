#!/usr/bin/env python3
"""Find real elimination sections in the exact 6³ 22-slot subtotal."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import json
import sympy as S
from fmm_a2203_kernel_dissection_no_double_replay import f

def main():
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==22)
 A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
 T=f(A);p=S.symbols('p0:16');M=S.zeros(15)
 for (a,b,c),z in T.items():M[b,c]+=z*p[a]
 for i in range(15):print(i,[(j,str(M[i,j]))for j in range(15)if M[i,j]],flush=True)
 g=M.det(method='domain-ge');ff=S.factor_list(g);print('factored',ff,flush=True)
 Q=[]
 for t,k in ff[1]:
    if S.Poly(t,*p).total_degree()!=1:continue
    V=tuple(int(t.coeff(x))for x in p);i=next(j for j,v in enumerate(V)if v)
    for h in (1,2):
       # Kernel of opposite flattening after killing A line V.
       d=len(J['dims']);m,n=[j for j in range(3)if j!=h]
       A0=S.zeros(J['dims'][h],(J['dims'][m]-1)*J['dims'][n])
       for w,c in T.items():
          for a in range(16):
            if a==i:continue
            u=int(w[0]==a)*V[i]-int(w[0]==i)*V[a]
            if u:A0[w[h],(a-(a>i))*J['dims'][n]+w[n]]+=c*u
       z=J['dims'][h]-A0.rank()
       print('linear',str(t),k,'pay',h,z,flush=True)
       Q.append(dict(linear=str(t),multiplicity=k,opposite_axis=h,charge=z))
 O=dict(M=[[str(x)for x in row]for row in M.tolist()],factors=[[str(t),n]for t,n in ff[1]],linear_charge=Q)
 Path('FMM-A2216-core22-determinant-flags-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
