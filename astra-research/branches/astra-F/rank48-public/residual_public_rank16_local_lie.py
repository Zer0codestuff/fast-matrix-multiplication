#!/usr/bin/env python3
'''Test whether each 12-term public rank16 axis is a local Lie-stabilizer motion.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,numpy as np
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_exact_tangents import chart,D

def main():
    n='4x4x4_48_201';J=json.loads((D/'public_rank16_rational_exact_tangents.json').read_text());J=next(x for x in J if x['name']==n);H=json.loads((D/'public_rank16_rational_local_tangent_support.json').read_text());H=next(x for x in H if x['name']==n);W,C,K=chart(n);V=[[F(x) for x in u] for u in J['exact_tangents']];out=[]
    for z in H['spaces']:
        I=z['changed_terms'];P=list(map(F,z['parameters'][0]));t=[sum(q*v[j] for q,v in zip(P,V)) for j in range(len(K))];E={(a,b,c):x for (a,b,c),x in zip(K,t)}
        rows=[]
        for p in (1009,65521):
            X=np.zeros((24*len(I),192+2*len(I)),dtype=np.int64);Y=np.zeros((24*len(I),1),dtype=np.int64)
            dims=[]
            for k in range(3):
                k0=np.array([[mod(x,p) for x in W[j][k]] for j in I],dtype=np.int64);r,_,_=eliminate(k0,p);dims.append(r)
            for k,m,u in product(range(len(I)),range(3),range(8)):
                h=I[k];i=(3*k+m)*8+u;f=[mod(x,p) for x in W[h][m]];X[i,64*m+8*u:64*m+8*(u+1)]=f
                if m<2:X[i,192+2*k+m]=-f[u]
                else:X[i,192+2*k:192+2*k+2]=f[u]
                Y[i,0]=mod(E.get((h,m,u),F(0)),p)
            r,_,_=eliminate(X,p,Y);a=np.count_nonzero(Y[r:]);rows.append({'prime':p,'marginal_dims':dims,'linear_rank':r,'obstruction_entries':int(a)})
            print('axis',z['parameters'][0],'p',p,'marginals',dims,'linear rank',r,'local incompatible',bool(a),flush=True)
        out.append({'axis':z['parameters'][0],'support':I,'tests':rows})
    (D/'public_rank16_local_lie.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
