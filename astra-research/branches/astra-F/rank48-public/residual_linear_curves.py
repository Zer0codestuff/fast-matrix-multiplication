#!/usr/bin/env python3
"""Find exact rational lines through the verified residual and search their integer representatives."""
from residual_exact_tangent import *
from fractions import Fraction as F
from collections import Counter
def load(name):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=json.loads((D/(name+'_residual_exact_tangent.json')).read_text())
    X=[[[F(v) for v in m] for m in t] for t in D0['residual_rational_rank16']]
    U=primitive(X);T=[t for _,t in U]
    V=[{int(k):F(x,d) for k,x in P.items()} for P,d in Q['non_gauge_tangent_dirs']]
    return D0,T,V
def direction(vec,V):
    A={}
    for c,v in zip(vec,V):add(A,v,F(c))
    return A
def apply_dir(T,v,t):
    return [[[F(x)+t*v.get(24*l+8*m+k,0) for k,x in enumerate(f)] for m,f in enumerate(row)] for l,row in enumerate(T)]
def coeff(T):
    U=[]
    for r in T:
        w=F(1,4);facts=[]
        for f in r:
            d=lcm(*(x.denominator for x in f));Z=[int(d*x) for x in f];g=gcd(*Z)
            if not g:return None
            w*=F(g,d);facts.append([x//g for x in Z])
        U.append((w,facts))
    return U
def check(T,D0):
    out={}
    for row in T:add(out,prod(row),F(1,4))
    return all(out.get(i,0)==v for i,v in enumerate(D0['residual']))
if __name__=='__main__':
    name=sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201'
    D0,T,V=load(name)
    print(name,'raw basis obstruction/cubic supports',[(len(quadratic(T,u)),len(cubic(T,u)),len(u)) for u in V],flush=True)
    stats=Counter();lines=[];w=None;minimum=17
    for v in itertools.product(range(-2,3),repeat=len(V)):
        if not any(v) or next(x for x in v if x)<0 or gcd(*v)!=1:continue
        X=direction(v,V);q=quadratic(T,X);c=cubic(T,X);stats['checked']+=1
        if not q:stats['quadratic_raw_vanishes']+=1
        if not c:stats['cubic_raw_vanishes']+=1
        if q or c:continue
        lines.append(v)
        for t in sorted({F(a,b) for a in range(-20,21) for b in (1,2,3,4,5,7,8,16)}):
            Y=apply_dir(T,X,t);W=coeff(Y)
            if not W:continue
            bad=sum(w.denominator!=1 for w,r in W)
            if bad<minimum:
                minimum=bad;assert check(Y,D0);w=(v,t,Y)
                print('new exact line/denominator record',v,t,bad,flush=True)
    print(name,stats,'number exact lines',len(lines),'min nonintegral',minimum,flush=True)
    r={'variant':name,'basis_tested':len(V),'counts':stats,'lines':lines,'least_fractional_terms':minimum}
    if w:
        v,t,Y=w;r.update({'record_line':v,'record_parameter':str(t),'record_terms':[[[str(x/4 if m==0 else x) for x in f] for m,f in enumerate(row)] for row in Y]})
    (D/(name+'_residual_exact_rational_lines.json')).write_text(json.dumps(r,separators=(',',':'))+'\n')
