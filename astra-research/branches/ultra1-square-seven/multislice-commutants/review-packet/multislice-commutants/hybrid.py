#!/usr/bin/env python3
"""Share old physical inputs across good companion packs and a cyclic remainder."""
from itertools import product
from pathlib import Path
import json
from compile_multislice import clock,ray_chart
from zero_refund import tape

H=Path(__file__).resolve().parent

def make(M,d,s):
    p,r=divmod(s,d);g=d*p
    assert p>=1 and r>=2
    P=clock(M,d,p,True)
    N=tape(M,r)
    A,B,w=ray_chart(M)
    S=p*p*d;G=[]
    for h,i,j in product(range(6),range(s),range(s)):
        x=[[u*s+i,0,t] for u,t in enumerate(A[h]) if t]
        y=[[v*s+j,0,t] for v,t in enumerate(B[h]) if t]
        o=[[i*s+j,0,w[h]]]
        if i<g:
            x += [[2*s+u-2*g,e,t] for u,e,t in P['gates'][h*g*g+i*g][0] if u>=2*g]
        else:
            x += [[2*s+2*g+u-2*r,e,t] for u,e,t in N['gates'][h*r*r+(i-g)*r][0] if u>=2*r]
        if j<g:
            y += [[2*s+u-2*g,e,t] for u,e,t in P['gates'][h*g*g+j][1] if u>=2*g]
        else:
            y += [[2*s+2*g+u-2*r,e,t] for u,e,t in N['gates'][h*r*r+(j-g)][1] if u>=2*r]
        if i<g and j<g:
            o += [[s*s+u-g*g,e,t] for u,e,t in P['gates'][h*g*g+i*g+j][2] if u>=g*g]
        if i>=g and j>=g:
            o += [[s*s+S+u-r*r,e,t] for u,e,t in N['gates'][h*r*r+(i-g)*r+j-g][2] if u>=r*r]
        G.append([x,y,o])
    meta=dict(kind='clock-hybrid',M=M,d=d,p=p,good_dimension=g,remainder=r,
              polynomial=P['metadata']['polynomial'])
    return dict(s=s,free_block_count=2,dims=[4*s-2,4*s-2,s*s+S+1],native_shape=[s,2,s],
                old_gates=6,scalar_terms=len(G),gates=G,metadata=meta,old_left=A,old_right=B,old_output=w)

if __name__=='__main__':
    Z=make(17,4,14)
    out=H/'clock17-s14-hybrid.json'
    out.write_text(json.dumps(Z,separators=(',',':'))+'\n')
    print(dict(dimensions=Z['dims'],micro_products=Z['scalar_terms'],partition=Z['metadata']),flush=True)
