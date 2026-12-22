"""Combine clean-ray quotients with flexible hybrid Koszul strip annihilation."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
from fractions import Fraction as Q
import sympy as sp
from fmm_a1382_pair_pin_annihilator_koszul import wedges,compress
from fmm_a1419_clean_pins_full_matrix_annihilator_choices import ray

def main():
 H=json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text());R=[]
 for idx in (1,4):
    Z=next(u for u in H if u['idx']==idx);d=Z['shape'];T={tuple(t):Q(z)for t,z in Z['tensor']};r=Z['allowance']
    E=[{int(h):tuple(map(Q,u))for h,u in P.items()}for P in Z['pin_vectors']];F=[];closed=False;best=None;t0=time.monotonic()
    for h in range(3):
        if time.monotonic()-t0>65:break
        b,c=(h+1)%3,(h+2)%3;n=d[h]
        S=list(dict.fromkeys(ray(P[h])for P in E if h in P))
        for I0 in sorted(it.product(range(2),repeat=len(S)),key=lambda x:-sum(x)):
            if time.monotonic()-t0>65:break
            X=[S[i]for i,u in enumerate(I0)if u]
            J=(sp.Matrix(X)if X else sp.zeros(0,n)).nullspace();D=list(d);D[h]=len(J)
            if D[h]<3:continue
            R0=co.defaultdict(list)
            for i,V in enumerate(J):
                for j,q in enumerate(V):
                    if q:R0[j].append((i,Q(q)))
            T0=co.defaultdict(Q)
            for t,z in T.items():
                for i,q in R0[t[h]]:T0[(*t[:h],i,*t[h+1:])]+=z*q
            T0={t:z for t,z in T0.items()if z}
            E0=[]
            for A in E:
                B0=A.copy()
                if h in A:
                   v=tuple(Q(V.dot(A[h]))for V in J)
                   if not any(v):continue
                   B0[h]=v
                (a,u),(a1,v)=sorted(B0.items());E0.append((a,u,a1,v))
            for p in (1,2,3,4):
                if p>=D[h]or time.monotonic()-t0>65:break
                if math.comb(D[h],p)*D[b]>2500:continue
                B=wedges(h,b,c,p,T0,D);per=math.comb(D[h]-1,p)
                for z in it.product(*( (0,)if h in (a,b0)else (0,1)for a,u,b0,v in E0)):
                    n0,c0,c1=compress(h,b,c,p,T0,D,E0,z,B)
                    data=dict(mode=h,degree=p,removed=I0,shape=D,stat=n0,threshold=r*per,split=z)
                    F.append(data)
                    if best is None or n0/(per or 1)>best['stat']/math.comb(best['shape'][best['mode']]-1,best['degree']):best=data
                    if n0>r*per:
                        print('CLOSED',idx,data,flush=True);closed=True;break
                if closed:break
            if closed:break
        if closed:break
    print(idx,'tests',len(F),'best',best,'closed',closed,flush=True)
    R.append(dict(idx=idx,closed=closed,best=best,tests=F))
 with Path('FMM-A1421-guided-koszul-pin-projection-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
