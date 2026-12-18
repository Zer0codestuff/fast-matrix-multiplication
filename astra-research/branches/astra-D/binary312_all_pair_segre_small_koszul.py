from binary312_all_pair_segre import *
from fractions import Fraction
from math import comb
from time import monotonic
def compress(T):
    A=[Linear(t[i]for t in T)for i in range(3)]
    def val(x,h):
        C=dict(zip(sorted(A[h].p),range(len(A[h].p))))
        u=0
        while x:
            i=x.bit_length()-1;u|=1<<C[i];x^=A[h].p[i]
        return u
    Q=[tuple(val(v,h)for h,v in enumerate(t))for t in T]
    return Q,[len(q.p)for q in A]

def koszul(T,dim,h,p):
    a=dim[h];s,t=(h+1)%3,(h+2)%3;b,c=dim[s],dim[t]
    L=[sum(1<<j for j in v)for v in combinations(range(a),p)]
    R=[sum(1<<j for j in v)for v in combinations(range(a),p+1)]
    idx={j:i for i,j in enumerate(R)}
    q=[0]*(len(R)*c)
    for x in T:
        for i,k in enumerate(L):
            v=sum(1<<(i*b+j)for j in bits(x[s]))
            for ii in bits(x[h]&~k):
                d0=idx[k|(1<<ii)]*c
                for l in bits(x[t]):q[d0+l]^=v
    rank=len(Linear(q).p);f=comb(a-1,p)
    return dict(axis=h,degree=p,rows=len(q),cols=len(L)*b,rank=rank,divisor=f,rational_bound=str(Fraction(rank,f)),lower=(rank+f-1)//f)
if __name__=='__main__':
    A=load_all()[0];Q=json.loads(Path('binary312_all_pair_segre_seven_bounded_result.json').read_bytes());O=[]
    for p0 in Q:
        for q in p0['components']:
            if q.get('status')!='unresolved' or q['dim']>30:continue
            R=[A[i]for i in q['indices']if i<313]
            T,d=compress(R);S=[]
            for h in range(3):
                for p in range(1,d[h]):
                    if min(comb(d[h],p)*d[(h+1)%3],comb(d[h],p+1)*d[(h+2)%3])//comb(d[h]-1,p)+1<q['baseline']:continue
                    start=monotonic();z=koszul(T,d,h,p);z['runtime']=monotonic()-start;S.append(z)
                    print(p0['h'],q['baseline'],z,flush=True)
                    if z['lower']>=q['baseline']:break
                else:continue
                break
            O.append(dict(main_axis=p0['h'],component=q['dim'],baseline=q['baseline'],marginal_dims=d,tests=S))
    Path('binary312_all_pair_segre_small_koszul_result.json').write_text(json.dumps(O,indent=2))
