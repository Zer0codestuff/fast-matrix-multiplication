"""Independent vectorized F3 audit of the A85 helper-substitution counts."""
from fmm_a86_exact_helper75 import *
from fmm_a83_atom_integral_beam import exact

def close(B,k,A0):
    qi=A0[k]
    R=np.asarray([rot(z.tolist(),k) for z in B],dtype=np.int64)
    l,m,n,p=R.shape;V0=batch_rank(R.reshape(l,m,n*p),3)
    r0=11-V0
    assert np.all(r0>=0)
    V=np.asarray(list(projvec(m,3)),dtype=np.int64)
    Z0=(V@qi.reshape(m,-1)).reshape(-1,n,p)%3
    r=batch_rank(Z0,3)
    assert np.all(r0<=min(n,p)+1)
    J=np.flatnonzero(r<=int(r0.max())+1)
    V=V[J]
    if not len(V):return np.ones(l,dtype=bool)
    # A rank-one tensor perturbation induces a rank<=1 perturbation in every slice.
    # Therefore original matrix ranks >cap+1 never enter this low-rank span.
    D=(R.reshape(l,m,n*p).swapaxes(1,2)@V.T).swapaxes(1,2).reshape(-1,n,p)%3
    K=batch_rank(D,3).reshape(l,len(V))
    L=(K<=r0[:,None])[:,:,None]*V[None]
    return batch_rank(L,3)<V0

def test(A,H):
    at=H['outside_axis'];c=H['input_scalar_mod3']
    K=H['input_K'];assert len(K)==2
    P=[None]*3;i=0
    for k in range(3):
       if k!=at:P[k]=np.asarray(K[i],dtype=np.int64);i+=1
    Z=np.asarray(list(product(range(3),repeat=len(A) if at==0 else len(A[0]))),dtype=np.int64)
    R=[];H0=Counter();S=[]
    Qa=np.asarray(A,dtype=np.int64);A0=[np.asarray(rot(A,z),dtype=np.int64) for z in range(3)]
    for j in range(0,len(Z),12):
        L=Z[j:j+12];P[at]=L
        if at==0:D=np.einsum('li,j,k->lijk',*P)
        elif at==1:D=np.einsum('i,lj,k->lijk',*P)
        else:raise ValueError
        Q=(Qa[None]+c*D)%3
        W=L
        for k in (2,0,1):
           if not len(W):break
           closed=close(Q,k,A0);H0[k]+=int(closed.sum());W=W[~closed];Q=Q[~closed]
        S.extend(''.join(map(str,v)) for v in W.tolist())
    return [H0[k] for k in range(3)],S

def main():
  import sys
  src,pr,hyp,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());H=json.loads(hyp.read_bytes())
  U,A=mk_compact(T,H['ids']);result=[]
  for r in H['results']:
     counts,s=test(A,r)
     assert counts==r['first_closing_mode_counts'] and s==r['shifts'],(r,counts,s)
     print(r['helper'],counts,s,flush=True)
     result.append(dict(helper=r['helper'],counts=counts,shifts=s,agrees=True))
  with out.open('x') as q:json.dump(dict(format=sh,ids=H['ids'],results=result),q,indent=2);q.write('\n')
if __name__=='__main__':main()
