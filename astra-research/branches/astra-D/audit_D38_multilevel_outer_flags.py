"""Exact multilevel nested paired flag enumeration for fixed rational outer factors."""
from pathlib import Path
from itertools import product,combinations,permutations
from functools import lru_cache as memo
from fractions import Fraction as F
import json,sys,time
from sympy import Matrix,eye
from flint import fmpq_mat,fmpq
D0=Path(__file__).resolve().parent
E=D0.parent/'astra-E';sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read as read_atom

def canonical(P,q):
 if not P:return ()
 M,r=fmpq_mat([[fmpq(F(t).numerator,F(t).denominator)for t in s]for s in P]).rref()
 return tuple(tuple(F(int(M[i,j].numerator),int(M[i,j].denominator))for j in range(q))for i in range(r))

def nth_intersections(raw,q):
 mats=[canonical(tuple(tuple(F(str(v))for v in s)for s in M.tolist()),q)for M in raw]
 @memo(None)
 def merge(X,Y):
    return canonical(tuple(sorted(set(X)|set(Y))),q)
 U=list(dict.fromkeys(X for X in mats if 0<len(X)<q));T=[()];seen={()}
 for S in T:
    for X in U:
       Q=merge(S,X)
       if len(Q)<q and Q not in seen:seen.add(Q);T.append(Q)
 bits=[];bases=[]
 for Q in T:
    bits.append(sum(1<<j for j,R in enumerate(mats)if len(R)<=len(Q)and merge(Q,R)==Q))
    bases.append(Matrix.hstack(*Matrix(Q).nullspace())if Q else eye(q))
 up=[{j for j,R in enumerate(T)if len(R)<=len(Q)and merge(Q,R)==Q}for Q in T]
 return bits,bases,up

def witness(seq,Li,Ri,rs,q):
 # Build paired spaces prefix-by-prefix; columns of X are left covector coordinates.
 X=Matrix(q,0,[]);Y=Matrix(q,0,[])
 for (a,b),r in zip(seq,rs,strict=True):
    L=Li[a];R=Ri[b];g=r-X.cols
    if X.cols:
       LA=L*Matrix.hstack(*(Y.T*L).nullspace())
       RA=R*Matrix.hstack(*(X.T*R).nullspace())
    else:LA=L;RA=R
    P=LA.T*RA;rows=tuple(P.T.rref()[1])[:g];assert len(rows)==g
    cols=tuple(P.extract(rows,range(P.cols)).rref()[1]);assert len(cols)==g
    X=Matrix.hstack(X,LA.extract(range(q),rows));Y=Matrix.hstack(Y,RA.extract(range(q),cols))
    assert (X.T*Y).det()
 H=Matrix.hstack(Y,*X.T.nullspace());assert H.det()
 return H

def flags(T,j,rs,emit=True,unit_primes=None):
 q=T[0][j].rows
 L,Li,upL=nth_intersections([M[j].T for M in T],q)
 R,Ri,upR=nth_intersections([M[(j-1)%3]for M in T],q)
 if unit_primes is not None:
    from audit_D42_smith_flag_lattices import saturated_span,units,witness as ring_witness
    Li=list(map(saturated_span,Li));Ri=list(map(saturated_span,Ri))
 @memo(None)
 def evalrank(a,b):
    P=Li[a].T*Ri[b]
    return len(P.rref()[1]) if unit_primes is None else units(P,unit_primes)
 @memo(None)
 def pairs(r):
    return tuple((a,b)for a in range(len(L))for b in range(len(R))if Li[a].cols>=r and Ri[b].cols>=r and evalrank(a,b)>=r)
 U=[((),())];stats=[]
 @memo(None)
 def next_pairs(p,r):
    if p is None:return pairs(r)
    return tuple((a,b)for a in upL[p[0]] if Li[a].cols>=r for b in upR[p[1]] if Ri[b].cols>=r and evalrank(a,b)>=r)
 for r in rs:
    P=pairs(r);S={}
    for path,masks in U:
      p=path[-1]if path else None
      for a,b in next_pairs(p,r):
       K=masks+(L[a]|R[b],);key=(a,b,K)
       if key not in S:S[key]=(path+((a,b),),K)
    U=list(S.values());stats.append((r,len(P),len(U)))
 # Pathwise masks can only be pruned now (full tuple, all later nesting already realized).
 R0=sorted({m:p for p,m in U}.items(),key=lambda z:-sum(t.bit_count()for t in z[0]))
 def dom(x,y):return all(a|b==b for a,b in zip(x,y,strict=True))
 class SupportAntichain:
    def __init__(self):self.I={};self.n=0
    def bits(self,m):
       for i,h in enumerate(m):
          while h:
             k=h&-h;yield i,k;h^=k
    def covered(self,m):
       ion=(1<<self.n)-1
       for k in self.bits(m):
          ion &= self.I.get(k,0)
          if not ion:break
       return bool(ion)
    def add(self,m):
       i=1<<self.n;self.n+=1
       for k in self.bits(m):self.I[k]=self.I.get(k,0)|i
 f=[];A=SupportAntichain()
 for m,p in R0:
    if A.covered(m):continue
    if not emit:f.append((m,None));A.add(m);continue
    H=witness(p,Li,Ri,rs,q) if unit_primes is None else ring_witness(p,Li,Ri,rs,q,unit_primes)
    Hi=H.inv();W=[]
    for r in rs:
       a,b=Hi[:r,:],H[:,:r]
       S=sum(1<<k for k,O in enumerate(T)if not any(a*O[j]) or not any(O[(j-1)%3]*b))
       W.append(S)
    W=tuple(W)
    assert dom(m,W) and all(a|b==a for a,b in zip(W,W[1:]))
    if not A.covered(W):
        f.append((W,[[str(v)for v in row]for row in H.tolist()]));A.add(W)
 final=[];A=SupportAntichain()
 for m,H in sorted(f,key=lambda z:-sum(v.bit_count()for v in z[0])):
    if not A.covered(m):final.append((m,H));A.add(m)
 return final,dict(ambient=(len(L),len(R)),stages=stats)
def run(source,out):
 J=json.loads(source if source.lstrip().startswith('[') else Path(source).read_text());Q=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes'] if z.get('file')}
 O=[]
 for i in J:
    S=Q[i];m=S['source'];T=read_atom(m['shape'],D[m['file']]);U=[];C=[];t=time.perf_counter()
    for j,p in enumerate(m['shape']):
       A=[]
       for r in range(1,p):
        f,g=flags(T,j,(r,));ours={m[0]for m,H in f};expected={q[0]for q in S['flags'][j][r]}
        # A witness may dominate with an extra accidental kill. Compare complete maximal frontiers.
        assert ours==expected,(i,j,r,len(ours),len(expected),ours^expected)
        A.append((r,len(ours)))
       rs=tuple(range(1,p));f,g=flags(T,j,rs)
       U.append(f);C.append(dict(axis=j,prefixes=rs,number=len(f),counts=g,reproduced_E48_single_threshold=A))
    O.append(dict(source_id=i,source=m,axes=C,complete_flags=U));print(i,m['shape'],[u['number']for u in C],time.perf_counter()-t,flush=True)
    Path(out).write_text(json.dumps(O,indent=2)+'\n')

if __name__=='__main__':run(sys.argv[1],sys.argv[2])
