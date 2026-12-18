#!/usr/bin/env python3
"""Independent exact polynomial verifier and nontrivial full FMM checkpoint for a rank-16 curve."""
from fractions import Fraction as Q
import gzip,itertools,json,sys
from pathlib import Path
from math import gcd,lcm
D=Path(__file__).resolve().parent
def add(a,b):
    c=a.copy()
    for i,x in enumerate(b):
        if i<len(c):c[i]+=x
        else:c.append(x)
    while len(c)>1 and not c[-1]:c.pop()
    return c
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]+=x*y
    while len(c)>1 and not c[-1]:c.pop()
    return c
def ev(a,x):
    r=Q(0)
    for y in reversed(a):r=x*r+y
    return r
def sparsev(v):
    d=lcm(*(x.denominator for x in v));z=[int(x*d) for x in v];g=gcd(*z)
    assert g>0
    return Q(g,d),[x//g for x in z]
def fmmrow(T,s):
    R=[];w=s
    for v in T:
        r,z=sparsev(v);w*=r;I=[(i,x) for i,x in enumerate(z) if x]
        R.append([len(I)]+[p for y in I for p in y])
    return ' '.join(map(str,[w.numerator,w.denominator]+sum(R,[])))
def main(name,curve):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())
    P=json.loads(curve.read_text())
    C=[(list(map(Q,a)),tuple(map(Q,b))) for a,b in P['pade']]
    BS=sorted({b for a,b in C});B=[Q(1)]
    for bs in BS:B=mul(B,bs)
    BC={b:[Q(1)] for b in BS}
    for b in BS:
        for bs in BS:
            if bs!=b:BC[b]=mul(BC[b],bs)
        assert mul(BC[b],b)==B
    ABC=[mul(a,BC[b]) for a,b in C]
    B3=mul(B,mul(B,B))
    aggregate=[[Q(0)] for i in range(512)]
    for i in range(16):
        for a,b,c in itertools.product(range(8),repeat=3):
            y=(a*8+b)*8+c
            f,g,h=[ABC[24*i+8*m+j] for m,j in enumerate((a,b,c))]
            aggregate[y]=add(aggregate[y],mul(mul(f,g),h))
    for j,u in enumerate(R['residual']):
        assert aggregate[j]==[Q(4*u)*n for n in B3] if u else aggregate[j]==[Q(0)]
    print('Exact coefficient identities',len(aggregate),'denominator common degree',len(B)-1,'degree max',max(len(f)-1 for f in aggregate),flush=True)
    fixed=[]
    for i in range(16):
        for a,b,c in itertools.product(range(8),repeat=3):
            f,g,h=[ABC[24*i+8*m+j] for m,j in enumerate((a,b,c))]
            q=mul(mul(f,g),h)
            if len(q)==len(B3):
                w=q[-1]/B3[-1]/4
                if w and w.denominator!=1 and q==[4*w*v for v in B3]:
                    fixed.append((i,a,b,c,str(w)))
    print('Constant nonintegral entries',len(fixed),'terms with one',sorted({f[0] for f in fixed}),'examples',list(dict.fromkeys(f[0] for f in fixed))[:6],fixed[:6],flush=True)
    results=[]
    for t in (Q(-1),Q(-2),Q(2),Q(3,2),Q(-1,2),Q(1,3),Q(-1,3)):
        if not ev(B,t):continue
        X=[ev(a,t)/ev(b,t) for a,b in C]
        T=[[[X[24*i+8*m+j] for j in range(8)] for m in range(3)] for i in range(16)]
        Y=[[[sum(c*d for c,d in zip(r,f)) for r in R['ambient_integer_embeddings'][m]] for m,f in enumerate(row)] for row in T]
        FF=[[[Q(x) for x in f] for f in row] for row in R['frozen_tensor_factorization']]
        wS=[Q(1)]*32+[Q(1,4)]*16
        Y=FF+Y
        nz=sum(bool(x) for tt in Y for f in tt for x in f)
        W=[]
        for w,tt in zip(wS,Y):
            for f in tt:w*=sparsev(f)[0]
            W.append(w)
        res=(sum(w.denominator!=1 for w in W),nz,t,W,Y,wS)
        results.append(res)
    for n,z,t,W,Y,wS in sorted(results,key=lambda r:r[:3]):
        print('full rank48',t,n,z,'weight denominators',sorted(set(w.denominator for w in W)),flush=True)
    n,z,t,W,Y,wS=min(results,key=lambda r:r[:3])
    output=D/(curve.stem+'_full_rank48_FMMQ1.txt.gz')
    with gzip.open(output,'wt') as f:
        f.write('FMMQ1 4 4 4 48\n')
        for s,T in zip(wS,Y):f.write(fmmrow(T,s)+'\n')
    print(output.name,'at param',t)
    (D/(curve.stem+'_independent_verification.json')).write_text(json.dumps({'num_polynomial_identities':512,'common_denominator_degree':len(B)-1,'max_degree':max(len(f)-1 for f in aggregate),'constant_nonintegral_term_coordinates':fixed,'full_scheme_at':str(t),'num_weights_non_integral':n,'num_nz':z},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',Path(sys.argv[2]) if len(sys.argv)>2 else D/'4x4x4_48_201_residual_verified_rational_curve_0_0_0_1.json')
