#!/usr/bin/env python3
"""Public dyadic DPS rank48: literal balanced sums and signed forward-error certificates."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import lcm
import sys,json,numpy as np
from scipy.optimize import minimize
sys.dont_write_bytecode=True
from verify_D815_signed_block_gram_forward_error import ldl

def sms(f):
    r=[l.strip() for l in f.read_text().splitlines() if l.strip() and not l.startswith('#')]
    m,n=map(int,r[0].split()[:2])
    M=[[Q(0)]*n for _ in range(m)]
    for x in r[1:]:
        u,v,w=x.split(); i,j=int(u),int(v)
        if i and j:M[i-1][j-1]=Q(w)
    return M

def load():
    u,v,w=[sms(Path(f'd801-dps-public-4x4x4-accurate_{tag}.sms')) for tag in 'LRP']
    T=[(a,b,[c[4*j+i]for i,j in product(range(4),repeat=2)]) for a,b,c in zip(u,v,zip(*w))]
    assert len(T)==48 and all(all(any(v) for v in x)for x in T)
    for ab,bc,ca in product(range(16),repeat=3):
        q=sum(a[ab]*b[bc]*c[ca] for a,b,c in T)
        assert q==int(ab%4==bc//4 and bc%4==ca//4 and ca%4==ab//4)
    return T
def ub(a,scale=1000):return str(Q(int(np.ceil(a*scale))+1,scale))
def grams(T):
    A=[list(v)for v in zip(*T)]
    S=[[[sum(c*d for c,d in zip(x,y))for y in U]for x in U]for U in A]
    return A,S
def entry(A,P,x,fit=None):
    U,V,W=A
    ids=[i for i in range(len(W))if W[i][x]]
    W0=[abs(W[i][x])for i in ids]
    D0=[[P[0][i][j]for j in ids]for i in ids];E0=[[P[1][i][j]for j in ids]for i in ids]
    if fit is None:
       w=np.array(W0,float)
       D=np.array(D0,float)*np.sqrt(w[:,None]*w[None,:]);E=np.array(E0,float)*np.sqrt(w[:,None]*w[None,:])
       def obj(k):
           t=np.exp(k/2);p,H=np.linalg.eigh(t[:,None]*D*t[None,:]);q,G=np.linalg.eigh(E/t[:,None]/t[None,:]);return (p[-1]+q[-1])/2,(p[-1]*H[:,-1]**2-q[-1]*G[:,-1]**2)/2
       z=minimize(obj,np.zeros(len(ids)),jac=True,method='BFGS',options={'gtol':1e-10,'maxiter':450})
       ww=np.rint(1e6*np.exp(z.x)).astype(int)
       a=np.sqrt(ww/1e6)
       p=np.linalg.eigvalsh(a[:,None]*D*a[None,:])[-1];q=np.linalg.eigvalsh(E/a[:,None]/a[None,:])[-1]
       return dict(ids=ids,weights=[str(Q(int(a),10**6))for a in ww],top=ub(p),bottom=ub(q))
    assert fit['ids']==ids
    rr,ss=Q(fit['top']),Q(fit['bottom'])
    av=list(map(Q,fit['weights']))
    a=ldl([[rr*int(i==j)/(av[i]*W0[i])-D0[i][j]for j in range(len(ids))]for i in range(len(ids))])
    b=ldl([[ss*int(i==j)*av[i]/W0[i]-E0[i][j]for j in range(len(ids))]for i in range(len(ids))])
    return dict(entry=x,n=len(ids),pivots=len(a)+len(b),min_A=float(min(a)),min_B=float(min(b)),cap=str((rr+ss)/2))
def frob(A,P,fit=None):
    V=2;U,W=0,1
    D0=[[a*b for a,b in zip(x,y)]for x,y in zip(P[U],P[W])]
    E0=P[V]
    if fit is None:
       D,E=np.array(D0,float),np.array(E0,float)
       def f(k):
           t=np.exp(np.r_[k,0.0]/2)
           p,H=np.linalg.eigh(t[:,None]*D*t[None,:]);q,G=np.linalg.eigh(E/t[:,None]/t[None,:])
           return np.log(p[-1])+np.log(q[-1]),H[:-1,-1]**2-G[:-1,-1]**2
       z=minimize(f,np.zeros(len(D)-1),jac=True,method='BFGS',options={'gtol':1e-10,'maxiter':450})
       ww=np.rint(1e6*np.exp(np.r_[z.x,0.0])).astype(int)
       a=np.sqrt(ww/1e6)
       p=np.linalg.eigvalsh(a[:,None]*D*a[None,:])[-1];q=np.linalg.eigvalsh(E/a[:,None]/a[None,:])[-1]
       return dict(singleton=V,weights=[str(Q(int(a),10**6))for a in ww],top=ub(p),bottom=ub(q))
    assert fit['singleton']==V
    rr,ss=Q(fit['top']),Q(fit['bottom'])
    av=list(map(Q,fit['weights']))
    a=ldl([[rr*int(i==j)/av[i]-D0[i][j]for j in range(len(av))]for i in range(len(av))])
    b=ldl([[ss*int(i==j)-sum(Z[i]*Z[j]/q for Z,q in zip(A[V],av))for j in range(16)]for i in range(16)])
    return dict(pair_pivots=len(a),singleton_pivots=len(b),min_A=float(min(a)),min_B=float(min(b)),upper_product=str(rr*ss))
def absolute(T):
    den=[lcm(*(v.denominator for t in T for v in t[j]))for j in range(3)]
    y=[np.array([[int(abs(v)*den[j])for v in s[j]]for s in T],dtype='int64')for j in range(3)]
    for A in y:assert int(A.max())<=10**3
    K=np.einsum('ti,tj,tk->kij',*y,optimize=False)
    D=den[0]*den[1]*den[2]
    # absolute full and slice flattenings, Frobenius dual and fixed coordinate
    F=K.reshape(16,-1);QF=F@F.T
    qs=[M@M.T for M in K]
    hi=[Q(ub(np.linalg.eigvalsh(QF)[-1]**.5/D)),
        Q(ub(max(np.linalg.eigvalsh(g)[-1]**.5/D for g in qs)))]
    for x,M in [(hi[0],QF)]+[(hi[1],M)for M in qs]:
       assert ldl([[(x*D)**2*int(i==j)-int(M[i,j])for j in range(16)]for i in range(16)])
    return list(map(str,hi))
def effort(T):
    n=[]
    def pow2(q):
       q=abs(q)
       return q.numerator.bit_count()==1 and q.denominator.bit_count()==1
    mm=[list(v)for v in zip(*T)]
    for U in mm[:2]+[list(zip(*mm[2]))]:
       d=max((len([x for x in t if x])-1).bit_length()+int(not all(pow2(x)for x in t if x))for t in U)
       col=sum(len([x for x in t if x])-1+sum(not pow2(x)for x in t if x)for t in U)
       n.append((d,col))
    return n
def main():
    T=load();A,P=grams(T)
    fname=Path('D818-dps48-signed-rational-weights.json')
    if '--reprice' in sys.argv:
        x=dict(frobenius=frob(A,P),entry=[entry(A,P,j)for j in range(16)])
        fname.write_text(json.dumps(x,indent=2)+'\n');return
    s=json.loads(fname.read_text())
    F=frob(A,P,s['frobenius'])
    G=[entry(A,P,j,s['entry'][j])for j in range(16)]
    p=Q('3.458');r=Q('2.663')
    assert Q(F['upper_product'])<p**4 and all(Q(x['cap'])<r*r for x in G)
    ab=absolute(T)
    ed=effort(T);depth=sum(x[0]for x in ed)
    print('depth, opcounts, absolute',ed,ab,flush=True)
    stats=[]
    for u in [Q(1,1024),Q(1,256),Q(1,16)]:
       eta=(1+u)**depth-1
       for tag,g,beta in zip(('Frobenius','max-entry'),(p*p,r*r),map(Q,ab)):
           w=g+eta*beta
           rr=Q(ub(float(w)**.5))
           pref=int(1+(eta/u)*beta/(g-1))+1
           assert w<rr*rr and 1+(eta/u)*beta/(g-1)<pref
           stats.append(dict(u=str(u),mode=tag,base=str(rr),prefactor=pref))
    out=dict(terms=48,Brent=4096,macro_depths=[x[0]for x in ed],
             explicit_primitive_non_sign_non_power2_linear_ops=[x[1]for x in ed],
             Frobenius_signed_base=str(p),max_entry_signed_base=str(r),Frobenius_signed_Gram=F,
             max_entry_signed_Gram=G,absolute_upper=ab,finite_exact_certificates=stats)
    Path('verify-D818-dps48-signed-forward-error.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items()if k not in ('max_entry_signed_Gram',)}))
if __name__=='__main__':main()
