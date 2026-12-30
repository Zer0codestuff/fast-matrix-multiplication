from fractions import Fraction as F
from itertools import product
from math import isqrt
from collections import Counter
import json
C=Counter()
def check(name, cond):
    assert cond, name
    C[name]+=1
def tree(T, gap, strategy, stop):
    R=isqrt(T-1)+1; lam=gap/(R+1)
    out=[]
    for xs in product((0,1), repeat=T):
        prob=F(1); z=y=s=a=e2=F(0); active=True; br=False
        es=[]; qs=[]; ps=[]; dels=[]; stopped=False
        zs_tau=ys_tau=ss_tau=aa_tau=dd_tau=energy_tau=var_tau=cross_tau=F(0)
        for t,x in enumerate(xs,1):
            m=T-t+1; q=F(1,2)+lam*z
            check('mean band',abs(q-F(1,2))<=gap)
            if qs: check('mean increment',abs(q-qs[-1])<=lam)
            eps=F(x)-q; prob*=q if x else 1-q
            d=sum((es[i]/(T-i-1) for i in range(len(es))),F(0))
            if strategy=='bridge':
                if not br: check('literal bridge residual',s==m*d)
                if abs(d)>F(1,4): br=True
                de=F(0) if br else d
            elif strategy=='truth': de=F(0)
            elif strategy=='sign': de=F(1,8)*(1 if s>0 else -1 if s<0 else 0)
            else: de=F(1,8)*(1 if (sum(xs[:t-1])+t)%2 else -1)
            p=q+de
            check('prediction bounds',0<=p<=1)
            if strategy=='bridge': check('bridge control domination',abs(de)<=abs(d))
            old=z; v=q*(1-q); was_active=active
            if active: z+=eps
            active=(active and abs(z)<R)
            s+=eps-de; y+=eps; a+=(F(1,2)-p)*(eps-de); e2+=de*de
            qs.append(q); ps.append(p); dels.append(de); es.append(eps)
            if not stopped:
                zs_tau=z; ys_tau=y; ss_tau=s; aa_tau=a; dd_tau+=de; energy_tau+=de*de
                if was_active: var_tau+=v
                cross_tau+=old*de
                if stop and max(abs(s),a)>=F(1,2): stopped=True
        if strategy=='bridge' and not br: check('bridge terminal',s==es[-1])
        thresh=sorted(set([F(0),F(1),F(1,2)]+ps))
        lhs=sum(((F(1,2)-p)*eps for p,eps in zip(ps,es)),F(0))
        integ=F(0)
        for lo,hi in zip(thresh,thresh[1:]):
            u=(lo+hi)/2
            h=[int(F(1,2)<u<=p)-int(p<u<=F(1,2)) for p in ps]
            check('literal threshold',all(abs(k)<=1 for k in h))
            integ+=(hi-lo)*sum(eps*k for eps,k in zip(es,h))
        check('exact integrated affine test',lhs==-integ)
        out.append((prob,zs_tau,ys_tau,ss_tau,aa_tau,dd_tau,energy_tau,var_tau,cross_tau,dels,es,s,e2))
    E=lambda fn: sum((r[0]*fn(r) for r in out),F(0))
    check('law mass',E(lambda r:1)==1)
    check('stopped variance',E(lambda r:r[1]**2)==E(lambda r:r[7]))
    check('stopped orthogonality',E(lambda r:r[1]*r[2])==E(lambda r:r[1]**2))
    check('stopped cross drift',E(lambda r:r[1]*r[5])==E(lambda r:r[8]))
    check('stopped affine identity',E(lambda r:r[4])==E(lambda r:r[6]+lam*r[1]**2-lam*r[1]*r[3]))
    check('stopped lower',(1+gap)*E(lambda r:max(abs(r[3]),r[4]))>=lam*E(lambda r:r[1]**2))
    if not gap:
        a={(t,i):4*E(lambda r:r[9][t]*r[10][i]) for t in range(T) for i in range(t)}
        for t in range(T):
            check('Bessel',E(lambda r:r[9][t]**2)>=sum((a[t,i]**2 for i in range(t)),F(0))/4)
        c=[sum((a[t,i] for t in range(i+1,T)),F(0)) for i in range(T-1)]
        for i,v in enumerate(c): check('covariance ledger',v==1-4*E(lambda r:r[11]*r[10][i]))
        check('energy lower',E(lambda r:r[12])>=sum((v*v/(T-i-1) for i,v in enumerate(c)),F(0))/4)
        check('terminal residual floor',E(lambda r:abs(r[11]))>=F(1,2))
    if not stop:
        check('mean active variance lower',E(lambda r:r[1]**2)>=F(9*T,64))
for T in range(1,9):
    for gap in (F(0), F(1,16), F(1,4)):
        for policy in ('bridge','truth','sign','history'):
            for stop in (False,True): tree(T,gap,policy,stop)
print(json.dumps({'controls':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
