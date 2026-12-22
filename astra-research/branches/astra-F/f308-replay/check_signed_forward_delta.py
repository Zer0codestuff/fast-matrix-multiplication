from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
anc=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(anc/'astra-F'/'f303-replay'))
from check_macro_operator import U,V,C,state,kron

def pd(A):
    d=lcm(*(F(x).denominator for row in A for x in row))
    B=[[int(d*x) for x in row] for row in A]
    last=1
    for i in range(len(B)):
        p=B[i][i];assert p>0
        for j in range(i+1,len(B)):
            for k in range(i+1,len(B)):
                r,rem=divmod(B[j][k]*p-B[j][i]*B[i][k],last)
                assert rem==0
                B[j][k]=r
        last=p
    return len(B)

def gram(A):return [[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
def base_macro():
    seed=list(zip(U,V,C));gs=(0,3,2,3,2,1,1)
    macro=[tuple(kron(x,y) for x,y in zip(u,state(v,g)))
              for u,g in zip(seed,gs) for v in seed]
    return seed,macro
def signed_frob(T,wt,claimed):
    a,b,c=map(list,zip(*T))
    Va,Wa=gram(b),gram(c)
    wa=list(map(F,wt['weights']));p,s=F(wt['upper_pair']),F(wt['upper_unpaired'])
    m=len(T);n=len(T[0][0])
    assert len(wa)==m and min(wa)>0 and p*s<claimed**2
    P=[[p*int(i==j)/wa[i]-Va[i][j]*Wa[i][j] for j in range(m)] for i in range(m)]
    S=[[s*int(i==j)-sum(F(a[t][i]*a[t][j],wa[t]) for t in range(m)) for j in range(n)] for i in range(n)]
    return pd(P)+pd(S)
def signed_max(T,wt,claimed):
    a,b,c=map(list,zip(*T));out=0
    for x,w in enumerate(wt):
        ids=[t for t,v in enumerate(c) if v[x]]
        assert ids==w['ids'] and all(abs(c[t][x])==1 for t in ids)
        Ag=gram([a[t] for t in ids]);Bg=gram([b[t] for t in ids])
        ds=list(map(F,w['weights']));p,s=F(w['top']),F(w['bottom'])
        assert min(ds)>0 and (p+s)/2<claimed
        n=len(ids)
        out+=pd([[p*int(i==j)/ds[i]-Ag[i][j] for j in range(n)] for i in range(n)])
        out+=pd([[s*int(i==j)*ds[i]-Bg[i][j] for j in range(n)] for i in range(n)])
    return out
def caps(g,G,g1,G1,rows):
    out=[]
    for d,base,c in rows:
        u=F(1,d);r=F(base); eta=(1+u)**10-1; eta1=(1+u)**5-1
        f=g+eta*G
        # Uniform over 0<u<=given u: replace f-1 by g-1 in prefactors,
        # and use nonnegative polynomial coefficients of eta/u and eta1/u.
        cap=(eta/u)*G/(g-1)
        tail=g1+eta1*G1*(1+1/u)
        assert f<r*r and 1+cap<c and (tail+cap)/r<c
        out.append(dict(u=str(u),base=str(r),even_cap=float(1+cap),odd_cap=float((tail+cap)/r)))
    return out
def main():
    nd=anc/'astra-D'
    Fw=json.loads((nd/'D815-signed-block-gram-rational-weights.json').read_text())
    Mw=json.loads((nd/'D817-signed-max-entry-rational-weights.json').read_text())
    seed,macro=base_macro()
    g=F('4.551')**2;g1=F('5.197');h=F('2.944')**2;h1=F('3.564')
    # No hidden extra addition on the path through one classical term:
    # each input local form has <=2 terms; output local decode <=4.
    c=[sum(v[x]!=0 for v in C) for x in range(4)]
    assert max(map(lambda x:sum(y!=0 for y in x),U+V))==2 and max(c)==4
    a=[signed_frob(seed,Fw['base'],g1),signed_frob(macro,Fw['macro'],g)]
    b=[signed_max(seed,Mw['base'],h1),signed_max(macro,Mw['macro'],h)]
    Fcaps=caps(g,F(31),g1,F('6.25'),[(1024,'4.585',17),(256,'4.686',18)])
    Mcaps=caps(h,F('11.15'),h1,F('4.374'),[(1024,'2.963',17),(256,'3.020',17)])
    print(json.dumps(dict(status='PASS',independent_signed_Frobenius_Gram_pivots=a,
                          independent_signed_max_Gram_pivots=b,finite_u_Frobenius=Fcaps,
                          finite_u_max=Mcaps,addition_depth=[2,2,6]),indent=2))
if __name__=='__main__':main()
