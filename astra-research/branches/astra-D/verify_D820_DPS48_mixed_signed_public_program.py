#!/usr/bin/env python3
"""Signed/mixed Gram bounds for the 284-op published DPS rank48 SLP."""
from verify_D819_public_DPS48_SLP_signed_forward_error import *

def qs(G):
    return [[sum(a*b for a,b in zip(u,v))for v in G]for u in G]

def spec_root(K,weights):
    D=np.sqrt(np.array(weights,float))
    v=np.linalg.eigvalsh(D[:,None]*np.array(K,float)*D[None,:])[-1]**.5
    q=Q(ub(v,10000))
    C=[[q*q*int(i==j)/weights[i]-K[i][j]for j in range(len(K))]for i in range(len(K))]
    z=ldl(C)
    return q,len(z),float(min(z))

def main():
 T=load();A=list(zip(*T));HP=[];H=[]
 for tag,n,r in [('L',16,48),('R',16,48),('P',48,16)]:
    A0,B,d,c=parse(Path(f'D818-public-accurate48-{tag}.slp'),n,r)
    expected=sms(Path(f'd801-dps-public-4x4x4-accurate_{tag}.sms'))
    assert [list(x)for x in A0]==expected
    HP.append(B if tag!='P' else [tuple(col[4*j+i] for i,j in product(range(4),repeat=2))for col in zip(*B)])
    H.append(max(d))
 L=[[qs(H0)for H0 in (X,Y)]for X,Y in zip(A,HP)]
 W=json.loads(Path('D818-dps48-signed-rational-weights.json').read_text())
 D=list(map(Q,W['frobenius']['weights']))
 sing=[spec_root(P,[1/a for a in D])for P in L[2]]
 pair=[spec_root([[p*q for p,q in zip(p0,q0)]for p0,q0 in zip(P,Q0)],D)for P,Q0 in product(L[0],L[1])]
 vals=[dict(Q=str(q),pivots=n,min_pivot_float=m)for q,n,m in sing+pair]
 vm=[]
 for x,o in enumerate(W['entry']):
    I=o['ids']
    assert all(HP[2][i][x]==abs(A[2][i][x])for i in range(48))
    ws=[abs(A[2][i][x])for i in I]
    w=list(map(Q,o['weights']))
    vv=[]
    for j in range(2):
      pp=[x*y if j==0 else x/y for x,y in zip(ws,w)]
      vv.append([spec_root([[P[i][j]for j in I]for i in I],pp)for P in L[j]])
    vm.append(vv)
 ulist=[Q(1,1024),Q(1,256),Q(1,16)]
 data=[]
 for u in ulist:
    a,b,c=[(1+u)**n-1 for n in H]
    p0,p1=[q[0]for q in sing]
    q0,q01,q10,q11=[q[0]for q in pair]
    v0=p0*q0
    v=(p0+c*p1)*(q0+a*q10+b*q01+a*b*q11)
    assert v0<Q('3.458')**2
    g0=max(l[0][0]*r[0][0]for l,r in vm)
    assert g0<Q('2.663')**2
    vv=[(1+c)*(l[0][0]+a*l[1][0])*(r[0][0]+b*r[1][0]) for l,r in vm]
    hh=[v-l[0][0]*r[0][0] for v,(l,r) in zip(vv,vm)]
    for tag,f,g,h in [('Frobenius',v,v0,v-v0),('max-entry',max(vv),g0,max(hh))]:
       t=Q(ub(float(f)**.5))
       cc=int(1+h/(u*(g-1)))+1
       assert t*t>f and cc>1+h/(u*(g-1))
       data.append(dict(u=str(u),mode=tag,base=str(t),prefactor=cc,leading_signed_bound=str(g)))
 o=dict(terms=48,Brent=4096,operator_path_depths=H,mixed_Frobenius_eigen_roots=vals,
        mixed_max_entry_eigen_roots=[[[dict(Q=str(q),pivots=n,min_pivot_float=m)for q,n,m in S]for S in T0]for T0 in vm],
        finite_exact_certificates=data)
 Path('verify-D820-dps48-mixed-signed-public-program.json').write_text(json.dumps(o,indent=2)+'\n')
 print(json.dumps({k:v for k,v in o.items()if k!='mixed_max_entry_eigen_roots'}))
if __name__=='__main__':main()
