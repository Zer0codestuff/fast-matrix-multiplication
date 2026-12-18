"""Finite projective audit of opportunities for a double cancellation after one rational Wells flip."""
from fractions import Fraction as F
import math,collections,itertools,json
from verify_tensor import read
from pathlib import Path

def primitive(v):
    y={i:F(x) for i,x in v if x}
    d=math.lcm(*(x.denominator for x in y.values()));a={i:int(x*d) for i,x in y.items()}
    if not a:return (),F(0)
    z=math.gcd(*a.values())*(-1 if a[min(a)]<0 else 1)
    return tuple(sorted((i,x//z) for i,x in a.items())), F(z,d)

def sumv(a,b,t):
    v=dict(a)
    for i,c in b:v[i]=v.get(i,0)+c*t
    return tuple(v.items())
def line_mod(v):
    q=tuple((i,int(x)%3) for i,x in v if int(x)%3)
    if not q:return ()
    s=q[0][1]
    return tuple((i,s*x%3) for i,x in q)
def unit_int(x):
    v=0
    while x%3==0:x//=3;v+=1
    return v,x%3
def unit(t):
    a,b=unit_int(t.numerator);c,d=unit_int(t.denominator)
    return a-c,b*d%3

def sat(a,b):
    # For rationally independent a,b choose a projectively saturated frame modulo 3.
    j,y=next((i,z) for i,z in b if z%3)
    c,e=primitive(sumv(a,b,-F(dict(a).get(j,0),y)))
    assert e
    al={line_mod(b),line_mod(c),line_mod(sorted(sumv(b,c,1))),line_mod(sorted(sumv(b,c,2)))}
    assert len(al)==4 and () not in al
    return al

def possible(a,b,v,u):
    if v>0:return {line_mod(a)},False
    if v<0:return {line_mod(b)},False
    r=line_mod(sorted(sumv(a,b,u)))
    return ({r},False) if r else (sat(a,b),True)

def relate(a,b,c):
    # Find unique t such that span(a+t*b)==span(c); no endpoint t=infty.
    A,B,C=map(dict,(a,b,c));j=next(iter(A));K=A.keys()|B.keys()
    i=next((i for i in K if A[j]*B.get(i,0)-A.get(i,0)*B.get(j,0)),None)
    assert i is not None
    d=A[j]*B.get(i,0)-A.get(i,0)*B.get(j,0)
    x=F(C.get(j,0)*B.get(i,0)-C.get(i,0)*B.get(j,0),d)
    y=F(A[j]*C.get(i,0)-A.get(i,0)*C.get(j,0),d)
    if not x or not y:return None
    if any(x*A.get(k,0)+y*B.get(k,0)!=C.get(k,0) for k in K|C.keys()):return None
    return y/x

def analyse(d,tt):
    norms=[]
    for wt,*f in tt:
        F0=[]
        for x in f:
            a,b=primitive(x);F0.append(a);wt*=b
        norms.append((wt,tuple(F0)))
    fac=[f for _,f in norms];mod=[list(map(line_mod,f)) for f in fac]
    partners=[]
    for s in range(3):
        q=collections.defaultdict(list)
        for i,f in enumerate(fac):q[f[s]].append(i)
        partners.append([(i,j) for g in q.values() for i,j in itertools.combinations(g,2)])
    original=[(s,i,j) for s in range(3) for i,j in partners[s]]
    assert len(original)==45
    def matches(modlines,pairs,degree=2):
        return [(s,i,j) for s,i,j in pairs if sum(modlines[i][k]==modlines[j][k] for k in range(3) if k!=s)>=degree]
    assert not matches(mod,original)
    R=[]
    for s,ii,jj in original:
      for i,j in ((ii,jj),(jj,ii)):
        v,w=(s+1)%3,(s+2)%3
        a,b=fac[i][v],fac[j][v]; c,d=fac[j][w],fac[i][w]
        ratio=norms[i][0]/norms[j][0]
        e,u=unit(-ratio)
        persistence=[(q,k,l) for q,k,l in original if not(q==v and i in (k,l) or q==w and j in (k,l))]
        ex=set()
        for f in fac:
            t=relate(a,b,f[v])
            if t:ex.add(t)
            q=relate(c,d,f[w])
            if q:ex.add(-q/ratio)
        cases=set();cases_sing=set(); cases_sing_next_sing=set()
        r0,r1=sorted({0,-e})[0],sorted({0,-e})[-1]
        probes={r0-1,r0,r1,r1+1}|({r0+1} if r0+1<r1 else set())
        for h,z in itertools.product(probes,(1,2)):
            m1,g1=possible(a,b,h,z)
            m2,g2=possible(c,d,h+e,u*z%3)
            assert not(g1 and g2)
            for x,y in itertools.product(m1,m2):
                new=[q.copy() for q in mod];new[i][v]=x;new[j][w]=y
                Q=matches(new,persistence)
                cases.update(Q)
                if g1 or g2:
                    cases_sing.update(Q)
                    cases_sing_next_sing.update(matches(new,persistence,1))
        exd=set();exsing=set(); exsing_next_sing=set()
        for t in ex:
            x,sx=primitive(sumv(a,b,t));z,sz=primitive(sumv(c,d,-ratio*t));assert sx and sz
            new=[q.copy() for q in mod];new[i][v]=line_mod(x);new[j][w]=line_mod(z)
            newpairs=list(persistence)
            newpairs.extend((v,min(i,k),max(i,k)) for k,f in enumerate(fac) if k!=i and x==f[v])
            newpairs.extend((w,min(j,k),max(j,k)) for k,f in enumerate(fac) if k!=j and z==f[w])
            U=matches(new,newpairs);exd.update(U)
            h,z=unit(t);g1=possible(a,b,h,z)[1];g2=possible(c,d,h+e,u*z%3)[1]
            if g1 or g2:
                exsing.update(U)
                exsing_next_sing.update(matches(new,newpairs,1))
        R.append(dict(first=[s,i,j],event_count=len(ex),possible_persistent_all=sorted(cases),
                      possible_persistent_after_single_cancellation=sorted(cases_sing),
                      possible_events_all=sorted(exd),possible_events_after_single_cancellation=sorted(exsing),
                      candidates_second_single_persistent=sorted(cases_sing_next_sing),
                      candidates_second_single_events=sorted(exsing_next_sing)))
    return R
if __name__=="__main__":
    d,t,r,l,h=read('../../../.local/ref/matmul/7x7x9_m313_Q.json'); R=analyse(d,t)
    stats={k:sum(bool(row[k]) for row in R) for k in R[0] if k.startswith('possible')}
    out=dict(input_sha=h,counts=stats,oriented_first_flips=len(R),event_count=sum(row['event_count'] for row in R),details=R,
             scope='safe overestimate: double proportionality only, not unit-weight compatibility of the second flip')
    with Path('next_double_flip_result.json').open('w') as q:json.dump(out,q,indent=2);q.write('\n')
    print(json.dumps({k:v for k,v in out.items() if k!='details'}))
