"""Simultaneous arbitrary same-bank ray packets, wider than scheduled shears."""
import collections as co, itertools as it,json
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
def dependencies(cols,p=None):
    piv={}; ker=[]
    conv=m.pm if p else (lambda a,p:a)
    def sub(v,w,a):
        for k,b in w.items():
            t=v.get(k,0)-a*b
            if p:t%=p
            if t:v[k]=t
            else:v.pop(k,None)
    for j,d in enumerate(cols):
        R={k:c for k,v in d.items()if (c:=conv(v,p))}; z={j:1}
        while R:
            k=min(R); v=R[k]
            if k not in piv:
                iv=pow(v,-1,p) if p else 1/v
                piv[k]=({a:((b*iv)%p if p else b*iv) for a,b in R.items()},
                        {a:((b*iv)%p if p else b*iv) for a,b in z.items()})
                break
            V,W=piv[k];sub(R,V,v);sub(z,W,v)
        else:ker.append(z)
    return list(piv),ker
def envelope(S,h):
    a,b=(h+1)%3,(h+2)%3
    Y=co.defaultdict(list)
    for i,D in enumerate(S):Y[m.ray(D[h])].append(i)
    groups=list(Y.values())
    cols=[];nm=[];val=[]
    for a0 in groups:
        for i,j in it.product(a0,repeat=2):
            cols.append({36*k+l:v*w for k,v in S[i][a].items()for l,w in S[j][b].items()})
            nm.append((i,j))
    return groups,nm,cols
def show(S,h):
    groups,nm,cols=envelope(S,h)
    piv,ker=dependencies(cols,m.P)
    K=[]
    if ker:
        pp,kk=dependencies(cols)
        assert len(pp)==len(piv)
        for z in kk:
            C={}
            for i,v in z.items():m.add(C,cols[i],v)
            assert not C
        K=[[[nm[i],str(v)]for i,v in sorted(z.items())] for z in kk]
    return len(cols),len(piv),K
def one(S,G,L,f):
    W=set(G['maximal_faces'][f])
    u=[(Q((-1)**f,2+f%7)if j==54 else Q(5+i%8,8+f%5))if j in W else Q(j!=54)for i,j in enumerate(m.AX)]
    S=m.evaluation(u)
    m.shear(S,L[21],u[6]**2/(1-u[6]**2));m.shear(S,L[0],-(u[-1]-1)**2/u[-1])
    for r in G['schedule']:
        if r in W:m.shear(S,L[r],Q((-1)**r,2+r%7))
    return S
def main():
    H=m.G; S=m.evaluation(m.A['base']); L,_=m.labels(S)
    base=[show(S,i) for i in range(3)];print('base',[(n,r,len(x))for n,r,x in base],flush=True)
    data=[];hist=co.Counter()
    for f in range(144):
        S1=one(S,H,L,f)
        R=[show(S1,i)for i in range(3)]
        data.append(R)
        for h,(n,r,x)in enumerate(R):hist[str((h,n,r))]+=1
        if f%12==11: print('completed',f+1,dict(hist),flush=True)
    with Path('FMM-A1238-parallel-ray-packet-envelope-exact-kernels.json').open('x')as file:
        json.dump(dict(portal=base,faces=data,counts=hist),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
