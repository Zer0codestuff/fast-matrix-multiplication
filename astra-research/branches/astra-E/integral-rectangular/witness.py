#!/usr/bin/env python3
"""Materialize the verified ordinary lifts and the matched primary integer controls."""
from core import *
import subprocess, gzip, hashlib
def author(n):
    lib=HERE.parents[3]/'.local/ref/FastMatrixMultiplication/schemes/results'
    p=lib/'ZT'/'8x16x16_m1254_ZT.json' if n==1254 else lib/'Z'/'12x16x16_m1830_Z.json'
    j=json.loads(p.read_bytes());assert j['m']==n and j['z2'] is False
    m,n,p0=s=j['n']
    A=[np.array(j[k],dtype=np.int64)for k in 'uvw']
    # The author stores its output factor in trace order.
    A=[A[0].reshape(len(A[0]),m,n),A[1].reshape(len(A[1]),n,p0),A[2].reshape(len(A[2]),p0,m).transpose(0,2,1)]
    return A,s,p
def primary_lifts():
    return [(x,e)for names in [('2x4x4-r26-perminov_cr92_cn130_ZT_reduced',1254),('3x4x4-r38-perminov_cr133_cn194_ZT_reduced',1830)]for q,e in [names]for x in load()if q in x['file']]
def matrix_rows(A):
    return [[[(i,int(k))for i,k in enumerate(r.reshape(-1))if k]for r in z]for z in A]
def check(A,s,parser=''):
    r=len(A[0]);Q=matrix_rows(A);msg=[f'{s[0]} {s[1]} {s[2]} {r}']
    for terms in zip(*Q,strict=True):
        for h in terms:msg.append(str(len(h))+' '+' '.join(str(i)+' '+str(c)for i,c in h))
    run=subprocess.run([str(HERE/'check.run')],input='\n'.join(msg)+'\n',capture_output=True,check=True,text=True)
    stats=list(map(int,run.stdout.split()));assert stats[:4]==[*s,r] and stats[-2:]==[0,0]
    return Q,dict(source=parser,shape=s,products=r,all_ordered_coefficients=stats[4],sparse_3fold_accumulations=stats[5],no_wrap_bound=stats[6],errors=stats[7],max_error=stats[8])
def emit(A,s,label,details):
    F,W=check(A,s,label)
    O=dict(shape=s,products=len(A[0]),factors=F,details=details,check=W)
    p=HERE/f'{label}.json.gz'
    p.write_bytes(gzip.compress((json.dumps(O,separators=(',',':'))+'\n').encode(),mtime=0))
    W.update(artifact=p.name,sha256=sh(p))
    print(W,flush=True)
    return W
def main():
    res=[]
    for x,e in primary_lifts():
        a=parse(x);s=tuple(4*k for k in x['format'])
        F=expanded(x['format'],a)
        res.append(emit(F,s,f'certificate-mm{"x".join(map(str,s))}-rank{len(F[0])}',
                        dict(source_file=x['file'],outer_sha256=SH,catalogue_sha256=sh(CAT),styles=[0]*3,inner=x['format'])))
        A,s,q=author(e)
        res.append(emit(A,s,f'control-mm{"x".join(map(str,s))}-rank{e}',
                        dict(author_file=q.name,author_source_sha256=sh(q))))
    o=HERE/'replay-receipt.json';o.write_text(json.dumps(res,indent=2)+'\n');print(o,sh(o))
if __name__=='__main__':main()
