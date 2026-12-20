"""Finite scouting only: filter anchor candidates by one square instead of only quadratic rank."""
from pathlib import Path
H=Path('fmm_Ballard_ten_anchor_scout.py').read_text();i0=H.index('def anchor(T,x,k):');i1=H.index('def sample(A):');head=H[:i0];tail=H[i1:];exec(head)

def anchor(T,x,k):
 d,b,c=T.shape;X=np.einsum('i,ijk->jk',x,T)%p0;s=rank(X)
 if s<k:return s,'low',None
 if s>k:return s,'high',None
 N=null(X);M=null(X.T).T
 V0=T@N%p0;W0=M@T%p0
 b0=rank(V0.transpose(0,2,1).reshape(-1,b));c0=rank(W0.reshape(-1,c));v0=rank(np.hstack((V0.reshape(d,-1),W0.reshape(d,-1))))
 if b0>d-1 or c0>d-1:return s,'side',[b0,c0,v0]
 if v0<d-1:return s,'drop',[b0,c0,v0]
 i=int(np.flatnonzero(x)[0]);V=np.delete(V0,i,axis=0);W=np.delete(W0,i,axis=0)
 G=np.vstack((quadrics(V),quadrics(W)));v=null(G);q=G.shape[1]-v.shape[1]
 if q>comb(d,2)-(d-1):return s,'quadrics',[b0,c0,v0,q]
 n=d-1;I,J=np.triu_indices(n);S=np.zeros((v.shape[1],n,n),dtype=np.int64);S[:,I,J]=v.T;S[:,J,I]=v.T;rs=rank(S.reshape(-1,n))
 return s,('square' if rs<n else 'pass'),[b0,c0,v0,q,rs]
exec(tail)
