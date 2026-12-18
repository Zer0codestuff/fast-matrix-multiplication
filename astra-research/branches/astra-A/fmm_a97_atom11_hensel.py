"""Independent exact obstruction / bounded integer lift of a compact ternary rank witness."""
from fmm_a86_exact_helper75 import *
from fmm_a83_atom_integral_beam import exact,Tm

def tensor_v(X):
    return sum(np.einsum('i,j,k->ijk',*t) for t in X)
def center(X,p):
    return (X+p//2)%p-p//2
def source(src):
    l=src.read_text().splitlines();*ds,r=map(int,l[0].split());R=[]
    assert r==len(l)-1
    for s in l[1:]:
       a=list(map(int,s.split()));W=[]
       for k,d in enumerate(ds):
           u,v=a[2*k:2*k+2];assert not u&v and (u|v)<1<<d
           W.append(np.asarray([(u>>i&1)-(v>>i&1) for i in range(d)],dtype=np.int64))
       R.append(tuple(W))
    return R,ds
def jacob(R,ds):
    cols=[]
    for t in R:
        for i,k in enumerate(ds):
           for r in range(k):
              u=list(t);u[i]=np.eye(k,dtype=np.int64)[r]
              cols.append(np.einsum('i,j,k->ijk',*u).reshape(-1))
    return np.asarray(cols,dtype=np.int64).T
def echelon(M):
    n,r=M.shape;A=M.copy()%3;G=np.eye(n,dtype=np.int64);p=0;I=[]
    for j in range(r):
       w=np.flatnonzero(A[p:,j])
       if not len(w):continue
       k=p+int(w[0]);A[[p,k]]=A[[k,p]];G[[p,k]]=G[[k,p]]
       if A[p,j]==2:A[p]=2*A[p]%3;G[p]=2*G[p]%3
       v=A[:,j].copy();v[p]=0
       A=(A-v[:,None]*A[p:p+1])%3;G=(G-v[:,None]*G[p:p+1])%3
       I.append(j);p+=1
       if p==n:break
    assert np.array_equal(A,G@M%3)
    K=[]
    for j in sorted(set(range(r))-set(I)):
       z=np.eye(r,dtype=np.int64)[j];z[I]=-A[:p,j]%3;K.append(z)
    return A,G,I,np.asarray(K,dtype=np.int64)
def lifts(R,ds,target,steps,beam,rng):
    J=jacob(R,ds);B,L,I,K=echelon(J);r=len(I);report=[];Q=[R]
    centerflat=lambda V:np.concatenate([x for t in V for x in t])
    idx=np.cumsum([0]+ds*len(R));n=J.shape[1]
    mx=lambda v:(int(np.abs(v).max()),int(np.abs(v).sum()))
    assert np.array_equal(tensor_v(R)%3,target%3)
    for k in range(1,steps+1):
       U=[];witnesses=[];a=3**k;ax=a*3
       for Z in Q:
         Y=tensor_v(Z);D=(target-Y).reshape(-1)
         assert np.all(D%a==0)
         if not np.any(D):return Z,dict(tangent_rank=r,jacobian_shape=list(J.shape),steps=report,exact=True)
         b=D//a%3
         e=L@b%3
         if np.any(e[r:]):
           j=r+int(np.flatnonzero(e[r:])[0])
           assert np.all(L[j]@J%3==0) and int(L[j]@b%3)!=0
           witnesses.append(dict(row=j,dual=L[j].tolist(),value=int(L[j]@b%3)))
           continue
         z=np.zeros(n,dtype=np.int64);z[I]=e[:r]
         un=centerflat(Z)
         probes=[z]
         if len(K):
            for _ in range(beam*5):probes.append((z+rng.integers(0,3,size=len(K))@K)%3)
            # Greedy polish in the homogeneous tangent kernel to prefer short representatives.
            vv=z.copy();wt=mx(center(un+a*vv,ax))
            for gr in rng.permutation(len(K)):
                 for t in (1,2):
                     zz=(vv+t*K[gr])%3;nt=mx(center(un+a*zz,ax))
                     if nt<wt:vv=zz;wt=nt
            probes.append(vv)
         for z in probes:
           V=center(un+a*z,ax)
           f=[[V[idx[i]:idx[i+1]] for i in range(j,j+3)] for j in range(0,len(idx)-1,3)]
           assert np.array_equal(tensor_v(f)%ax,target%ax)
           U.append((mx(V),tuple(V.tolist()),f))
       info=dict(level=k+1,considered=len(Q),accepted=len(U),obstructed=len(witnesses),obstruction_witness=witnesses[0] if witnesses else None)
       if not U:report.append(info);break
       U.sort(key=lambda t:(t[0],t[1]));seen=set();Q=[]
       for H,V,ff in U:
          if V in seen:continue
          Q.append(ff);seen.add(V)
          if len(Q)>=beam:break
       info['smallest_max_entry']=U[0][0][0];report.append(info)
    for W in Q:
       if np.array_equal(tensor_v(W),target):return W,dict(tangent_rank=r,jacobian_shape=list(J.shape),steps=report,exact=True)
    return None,dict(tangent_rank=r,jacobian_shape=list(J.shape),steps=report,exact=False)

def main():
  import sys
  src,pr,wit,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  Y,info=lifts(R,ds,np.asarray(A,dtype=np.int64),5,12,np.random.default_rng(55019))
  if Y:
     V=[tuple(mix(U[k],q) for k,q in enumerate(t)) for t in Y]
     doc=out.with_name(out.stem+'-exact-atom.json');render(sh,V,doc);info['exact_atom']=str(doc)
     if len(V)<=len(ids):render(sh,[t for i,t in enumerate(T) if i not in ids]+V,out.with_name(out.stem+'-FULL-scheme.json'))
  info['witness_terms']=len(R)
  with out.open('x') as q:json.dump(info,q,indent=2);q.write('\n')
  print({k:v if k!='steps' else [(z['level'],z['accepted'],z['obstructed']) for z in v] for k,v in info.items()})
if __name__=='__main__':main()
