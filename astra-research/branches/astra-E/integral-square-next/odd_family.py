#!/usr/bin/env python3
"""Uniform (2q+1)-square ragged Pan family with a verified four-product boundary rebate."""
from materialize import *
def plan(q):
    n=2*q+1;h=q+1
    E=((h,q,q),(h,h,q),(h,h,h),(q,h,h),(q,q,h),(q,q,q),(h,h,h))
    R=[
      [0,4,[h*q*q+2*h*q+q*q,(h,q,q),False]],
      [1,3,[q*h*h+h*h+2*q*h,(q,h,h),True]],
      [2,6,[h**3+3*h*h,(h,h,h),False]]
    ]
    nleaf={9:486,10:651,12:1068}[q]
    return dict(source='derived/section2/2x2x2-r7-derived-e90d233.json',shape=(2,2,2),format=n,
         widths=[(q,q+1)]*3,inner=E,paired=R,before_pair=None,rank=3*q**3+15*q*q+16*q+5+nleaf),nleaf

def dead_proof(q,shape,show=False):
    # No evaluated matrices required. Check the structurally zero two corrections
    # and the cancellation of two aggregate output coefficients over all q.
    h=q+1;n=2*q+1
    A2,B2,C2,A6,B6,C6=shape
    assert A2==B2==[[0,1],[1,0]] and C2==[[1,0],[0,1]]
    assert A6==[[0,1],[0,-1]] and B6==[[0,0],[1,1]] and C6==[[0,0],[0,-1]]
    def i1(i):return q if i==0 else 0 if i==q else i
    out=[]
    for i,j,k in product(range(h),repeat=3):
        if j==i and k==i1(i) and max(i,k)==q:out.append((i,j,k))
    assert out==[(0,0,q),(q,q,0)]
    return dict(aggregate=out,P2=[q,q],P3=[q,q])

def main():
    data=load();out=[]
    for q in list(map(int,sys.argv[1:]))or [9,10,12]:
        p,leaf_r=plan(q);n=p['format']
        outer=parse(next(r for r in data if r['file']==p['source']))
        d=dead_proof(q,[y[t].tolist()for t in (2,6)for y in outer])
        X,log,b=compile(n,p,data);assert p['rank']-len(X)>=4 and X
        cert=check(n,X)
        w=dict(shape=[n]*3,construction=p,exact=cert,method='uniform odd family, four explicit high-leaf zero products',
            factors=[[[[i,c]for i,c in sorted(u.items())]for u in t]for t in X],
            paired_entry_log=log,before_exact_fuse=b,catalogue_source_sha=sh(CAT),high_pair_zero_certificate=d)
        f=H/f'certificate-odd-family-{n}-m{len(X)}.json.gz';f.write_bytes(gzip.compress((json.dumps(w,separators=(',',':'))+'\n').encode(),mtime=0))
        cert.update(file=f.name,sha256=sh(f),inner_leaf_rank=leaf_r,locally_zero=d,plan=log)
        out.append(cert);print(cert,flush=True)
    p=H/'odd-family-replay.json';p.write_text(json.dumps(out,indent=2)+'\n');print(p,sh(p),flush=True)
if __name__=='__main__':main()
