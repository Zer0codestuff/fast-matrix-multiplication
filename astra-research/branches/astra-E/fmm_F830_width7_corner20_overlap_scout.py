#!/usr/bin/env python3
"""Width-seven one-corner border20 target, from two complementary primary 11s."""
from fmm_F811_width5_corner14_overlap_scout import *
from F757_verify_width6_geometric_upper19 import X11,transpose_factor
from itertools import product,combinations
from random import Random
from time import monotonic

def masks7(X,q,p,sub):
    Fs=[t[q] for t in X]
    fs=Fs+[{(i,0):1}for i in [10*w+k for w,k in product(range(1,8),(1,2))]]
    if sub:
        V=[{(i,0):a for (i,e),a in F.items() if e==S.val(F)} for F in Fs]
        for j,k in combinations(V,2):
            for m in (1,-1):
                u=j.copy()
                S.add(u,k,m,p)
                if u: fs.append(u)
    seen=set()
    for F in fs:
        u=S.val(F);h=S.shifted(F,-u)
        for t in range(4):
            L={k:v for k,v in h.items() if k[1]<=t}
            z=tuple(sorted(L.items()))
            if z in seen:continue
            seen.add(z)
            f={i:v for (i,e),v in L.items() if e==0}
            if not f or any((f.get(a,0)*f.get(b+1,0)-f.get(a+1,0)*f.get(b,0))%p
                          for a,b in combinations([11,21,31,41,51,61,71],2)):continue
            yield L,min(f)

def run7(p,cap,offset,sub,costlier):
    X0=[T.mod(F,p)for A,B,C in X11 for F in (transpose_factor(A),C,B)]
    X=[X0[k:k+3]for k in range(0,len(X0),3)]
    def m(F):return rowmap(F,{1:1,2:5,3:6,4:7})
    X2=[[m(a),b,m(c)]for a,b,c in X]
    eye=(1,0,0,1); ex=(0,1,1,0)
    target={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,8) for k,j in product((1,2),repeat=2)}
    Pa=[(0,b,a,0)for a,b in product([1,-1],repeat=2)]
    Pc=[z for z in product((-1,0,1),repeat=4)if (z[0]*z[3]-z[1]*z[2])%p and next(x for x in z if x)!=-1]
    charts=list(product(Pa,Pc,(1,2,3),(1,-1)))
    rng=Random(830);rng.shuffle(charts)
    charts[:0]=[(ex,eye,s,c)for s,c in product((1,2,3),(1,-1))]
    total=0;minds=0;states=0;best=23;t0=monotonic()
    for idx,ch in enumerate(charts[offset:offset+cap],offset):
        H=X+transform(X2,*ch,p)
        V=[canon(t,p)for t in H];V=[t for t in V if t]
        assert S.brent(V,p)==target,(ch,S.brent(V,p))
        for q in (0,2):
            for L,i in masks7(V,q,p,sub):
                Y=S.crop(V,q,L,i,p);Y=[canon(t,p)for t in Y]
                assert None not in Y
                expected={}
                for (a,b,c,e),coef in target.items():
                    k=(a,b,c)[q]
                    for j,cc in ([(k,1)]if k!=i else [(j,-x*pow(L[i,0],-1,p)%p)for (j,m),x in L.items()if m==0 and j!=i]):
                        row=[a,b,c,e];row[q]=j;row=tuple(row)
                        expected[row]=(expected.get(row,0)+coef*cc)%p
                expected={k:v for k,v in expected.items()if v}
                assert len(expected)>=26
                assert S.brent(Y,p)==expected,(q,L,i,expected,S.brent(Y,p));total+=1
                if len(Y)<best:
                    best=len(Y);print(json.dumps(dict(idx=idx,total=total,best=best,loc='mask',sec=monotonic()-t0,mask=str((q,i,L)),chart=ch)),flush=True)
                def win(Z,mm):
                    out=dict(idx=idx,total=total,best=len(Z),loc=str(mm),chart=ch,mask=str((q,i,L)),
                         tape=[[[a,e,v]for (a,e),v in sorted(f.items())]for t in Z for f in t],
                         target=[[a,b,c,e,v]for (a,b,c,e),v in sorted(expected.items())])
                    print(json.dumps(out),flush=True);return out
                if len(Y)<=20:return win(Y,[])
                for Z,m in descend(Y,p,costlier):
                    states+=1
                    if len(Z)<best:
                        best=len(Z);print(json.dumps(dict(idx=idx,total=total,best=best,loc=str(m),sec=monotonic()-t0,mask=str((q,i,L)),chart=ch)),flush=True)
                    if len(Z)<=20:return win(Z,[m])
                    if len(Z)==21:
                        minds+=1
                        for U,mm in descend(Z,p,costlier):
                            if len(U)<=20:return win(U,[m,mm])
        if (idx-offset+1)%5==0:print(json.dumps(dict(idx=idx,total=total,best=best,states=states,minds=minds,sec=monotonic()-t0)),flush=True)
    return dict(result=None,p=p,total=total,best=best,states=states,minds=minds,sec=monotonic()-t0)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('p',type=int);a.add_argument('cap',type=int);a.add_argument('--offset',type=int,default=0);a.add_argument('--sub',action='store_true');a.add_argument('--pairs',action='store_true')
    x=a.parse_args();print(json.dumps(run7(x.p,x.cap,x.offset,x.sub,x.pairs)),flush=True)
