#!/usr/bin/env python3
from core import *
from arithmetic import primary_scan,freeze
# Read exact child formulas pinned by wide.py; do not import its writer.
from collections import Counter
import gzip

def flat(p):
    j=json.loads(gzip.decompress(p.read_bytes()));s=tuple(j['shape']);A=[]
    for z,uv in zip(j['factors'],dims(s),strict=True):
        x=np.zeros((len(z),np.prod(uv)),dtype=np.int64)
        for t,row in enumerate(z):
            for i,c in row:x[t,i]=c
        A.append(x.reshape(len(z),*uv))
    return A,s,j
def compose_maps(B,a):
    W=[]
    for k,(u,v)in enumerate(dims(a)):
        z=B[k]
        J=np.eye(u*v,dtype=np.int64).reshape(u*v,u,v)
        w=[]
        for row in z:
            p=np.einsum('ij,tuv->tiujv',row,J).reshape(u*v,z.shape[1]*u*z.shape[2]*v)
            w.append(p)
        W.append(w)
    return W
def main():
    data=load();e=next(x for x in data if x['file']=='known/section5/4x4x5-r61-perminov_cr233_fv93_cn452_ZT_reduced-efdf6db.json')
    ch=next(x for x in data if x['file']=='known/section4/4x4x4-r49-perminov_cr159_fv100_cn474_ZT_reduced-2c050f4.json')
    Z0=parse(e);Z1=parse(ch)
    A,s,j=flat(HERE/'certificate-mm16x16x20-rank2928.json.gz')
    X,s0=expanded((4,4,5),Z0,with_maps=True);assert all(np.array_equal(a,b)for a,b in zip(A,X,strict=True))
    R=[freeze(A,s,[primary_scan(P,i,A[i][0].size,2928)for i,P in enumerate(s0)],[e['file'],SH,sh(CAT)])]
    B,s,j=flat(HERE/'control-mm16x16x20-rank2989.json.gz')
    ws=compose_maps(Z1,(4,4,5))
    s0=[[(W,Z0[i].reshape(61,-1))for W in ws[i]]for i in range(3)]
    R.append(freeze(B,s,[primary_scan(P,i,B[i][0].size,2989)for i,P in enumerate(s0)],[e['file'],ch['file'],sh(CAT)]))
    p=HERE/'cost-control-2989.json';p.write_text(json.dumps(R,indent=2)+'\n');print(p,sh(p))
if __name__=='__main__':main()
