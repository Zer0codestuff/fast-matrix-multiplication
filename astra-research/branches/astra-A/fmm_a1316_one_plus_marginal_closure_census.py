"""One plus may join exactly two packets; enumerate subsequent possible marginal contacts."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,gzip
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def bit(D):
    assert all(v.denominator==1 for v in D.values())
    return sum((int(v)%2)<<k for k,v in D.items())
def extend(B,V):
    P=B.copy()
    for x in V:
        while x:
            k=x.bit_length()-1
            if k not in P:P[k]=x;break
            x^=P[k]
    return P
def main():
    H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
    S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
    Q0=[[[S[i][h]for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
    B=[[[bit(V)for V in W]for W in X]for X in Q0]
    N=len(P);A=co.Counter();V=[]
    for i,j in it.combinations(range(N),2):
        Q1=[extend({},B[i][h]+B[j][h])for h in range(3)]
        bad=[];exact=[]
        for k in range(j+1,N):
            z=[]
            for h in range(3):
                u=extend(Q1[h],B[k][h]);d=len(Q1[h])+len(B[k][h])-len(u)
                if d:z.append(h)
            if z:
                bad.extend(z)
                for h in z:
                    p0,R=dependencies(Q0[i][h]+Q0[j][h]+Q0[k][h])
                    if R:exact.append((k,h,len(R)));V.append((i,j,k,h,len(R)))
        A['binary_contact_incidences']+=len(bad)
        A['rational_contact_incidences']+=len(exact)
    T=co.Counter(tuple(sorted((len(P[i]),len(P[j]),len(P[k]))))for i,j,k,h,w in V)
    print('packets',N,'counts',A,'types exact',dict(T),flush=True)
    for i,j,k,h,w in V[:17]:print('triple',P[i],P[j],P[k],h,w,flush=True)
    with Path('FMM-A1316-one-plus-marginal-closure-census-result.json').open('x')as file:
        json.dump(dict(packet=P,counts=A,contacts=V),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
