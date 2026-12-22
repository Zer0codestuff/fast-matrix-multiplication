#!/usr/bin/env python3
"""Signed block certificate for Frobenius input, max-entry output."""
from verify_D815_signed_block_gram_forward_error import *

def per_slice(T,label,g,do=True):
 A,B,C=np.asarray(T,dtype=np.int64).transpose(1,0,2)
 P=A@A.T;T2=B@B.T
 J=[]
 all_cert=json.loads(Path('D817-signed-max-entry-rational-weights.json').read_text())[label] if do else None
 for x in range(C.shape[1]):
  ids=np.nonzero(C[:,x])[0]; w=abs(C[ids,x])
  assert set(w)=={1}
  D=P[np.ix_(ids,ids)];E=T2[np.ix_(ids,ids)]
  if not do:
    def obj(k):
       t=np.exp(k/2);p,H=np.linalg.eigh(t[:,None]*D*t[None,:]);q,G=np.linalg.eigh(E/t[:,None]/t[None,:]);return (p[-1]+q[-1])/2,(p[-1]*H[:,-1]**2-q[-1]*G[:,-1]**2)/2
    z=minimize(obj,np.zeros(len(ids)),jac=True,method='BFGS',options={'gtol':1e-10,'maxiter':450})
    ww=np.rint(1e6*np.exp(z.x)).astype(int)
    av=np.sqrt(ww/1e6)
    p=np.linalg.eigvalsh(av[:,None]*D*av[None,:])[-1];q=np.linalg.eigvalsh(E/av[:,None]/av[None,:])[-1]
    J.append(dict(ids=list(map(int,ids)),weights=[str(Q(int(a),10**6))for a in ww],top=str(Q(int(np.ceil(p*1000)+1),1000)),bottom=str(Q(int(np.ceil(q*1000)+1),1000))))
    continue
  rec=all_cert[x]
  assert rec['ids']==list(map(int,ids))
  r,s=Q(rec['top']),Q(rec['bottom'])
  av=list(map(Q,rec['weights']))
  assert min(av)>0 and (r+s)/2<g
  a=ldl([[r*int(i==j)/av[i]-int(D[i,j])for j in range(len(ids))]for i in range(len(ids))])
  b=ldl([[s*int(i==j)*av[i]-int(E[i,j])for j in range(len(ids))]for i in range(len(ids))])
  J.append(dict(entry=x,products=len(ids),pivots=len(a)+len(b),min_A=float(min(a)),min_B=float(min(b)),cap=str((r+s)/2)))
 return J
def main():
 S=list(zip(R.U,R.V,R.C));G=(0,3,2,3,2,1,1)
 M=[tuple(R.kron(a,b) for a,b in zip(s,R.state(t,g))) for s,g in zip(S,G) for t in S]
 assert R.brent(S,2)==64 and R.brent(M,4)==4096
 p=Q('2.944');g=p*p;g1=Q('3.564')
 write='--reprice' in sys.argv
 p1=per_slice(S,'base',g1,not write);p2=per_slice(M,'macro',g,not write)
 if write:
   Path('D817-signed-max-entry-rational-weights.json').write_text(json.dumps(dict(base=p1,macro=p2),indent=2)+'\n');return
 absm=Q('11.15');absb=Q('4.374')
 for T0,q in [(S,absb),(M,absm)]:
    for H in R.kernel(T0):
      K=np.asarray(H,dtype=np.int64)
      X=K@K.T
      assert ldl([[q*q*int(i==j)-int(X[i,j])for j in range(len(K))]for i in range(len(K))])
 finite=[]
 for d,qq,cc,tail in [(1024,'2.963',17,26),(256,'3.020',17,27)]:
    u=Q(1,d); eta=(1+u)**10-1; eps=(1+u)**5-1
    r=Q(qq)
    assert g+absm*eta<r*r
    ratio=(eta/u)*absm/(g-1)
    assert 1+ratio<cc
    assert g1+absb*eps*(1+1/u)<tail
    assert tail+ratio<cc*r
    finite.append(dict(u=str(u),base=str(r),prefactor=cc))
 o=dict(macro_upper_limit_base=str(p),macro_local_factor=str(g),single_local_upper=str(g1),
        orientation=G,macro_signed_inequalities=p2,base_signed_inequalities=p1,
        absolute_macro_upper=str(absm),absolute_base_upper=str(absb),finite=finite,
        equation_checks=[64,4096])
 Path('verify-D817-signed-max-entry-forward-error.json').write_text(json.dumps(o,indent=2)+'\n')
 print(json.dumps({k:v for k,v in o.items()if k not in ('macro_signed_inequalities','base_signed_inequalities')}))
if __name__=='__main__':main()
