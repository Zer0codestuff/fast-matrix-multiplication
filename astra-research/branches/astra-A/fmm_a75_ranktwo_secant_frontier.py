"""Enumerate every useful line-extension of a finite-field matrix space by rank-two secants."""
from fmm_a73_slice_metric import *
from collections import defaultdict
from itertools import islice
import hashlib

def projvec(m,p):
    return ([0]*i+[1]+list(z) for i in range(m) for z in product(range(p),repeat=m-i-1))

def canon(x,p):
    x=tuple(int(t%p) for t in x)
    a=next((v for v in x if v),0)
    return tuple(t*pow(a,-1,p)%p for t in x) if a>1 else x

class Span:
    def __init__(self,V=(),p=3):
        self.p=p;self.B={}
        for q in V:self.add(q)
    def rem(self,x):
        p=self.p;x=tuple(int(z%p) for z in x)
        for i,b in self.B.items():
            a=x[i]
            if a:x=tuple((u-a*v)%p for u,v in zip(x,b))
        return x
    def add(self,x):
        x=self.rem(x);j=next((i for i,v in enumerate(x) if v),None)
        if j is not None:self.B[j]=canon(x,self.p);return True
        return False

def chart(T,U,ids,k):
    x,y=(k+1)%3,(k+2)%3
    B=[coord(U[x],primitive(T[i][x])[0]) for i in ids]
    C=[coord(U[y],primitive(T[i][y])[0]) for i in ids]
    E=[tuple(u*v for u in b for v in c) for b,c in zip(B,C)]
    gs,V,G=smith(list(zip(*E)))
    return [tuple(map(int,v)) for v in V]

def residual_columns(M):
    e=Span()
    piv=[]
    for i,c in enumerate(zip(*M)):
        if e.add(c):piv.append(i)
    assert len(piv)==2
    R=[[r[i] for i in piv] for r in M];f=Span()
    I=[]
    for j,u in enumerate(R):
        if f.add(u):I.append(j)
    assert len(I)==2
    a,b=R[I[0]];c,d=R[I[1]];t=pow((a*d-b*c)%3,-1,3)
    V=[[(d*x-b*y)*t%3 for x,y in zip(M[I[0]],M[I[1]])],
       [(-c*x+a*y)*t%3 for x,y in zip(M[I[0]],M[I[1]])]]
    return R,V

def splits(M):
    R,V=residual_columns(M)
    for (a,b), (c,d) in product(projvec(2,3),repeat=2):
        t=(a*c+b*d)%3
        if not t:continue
        t=pow(t,-1,3)
        B=[(a*x+b*y)%3 for x,y in R];C=[(c*x+d*y)*t%3 for x,y in zip(*V)]
        yield tuple(x*y%3 for x in B for y in C)

def classify(E,shape,size=3072,cap=2):
    # rank<=cap only: after cap pivots, a nonzero residual implies rank>cap.
    d,n=shape
    g=projvec(len(E),3);Q=np.asarray(E,dtype=np.int64)%3
    while V:=list(islice(g,size)):
        A=(np.asarray(V,dtype=np.int64)@Q).reshape(-1,d,n)%3
        B=A.copy();R=np.arange(len(A));r=np.zeros(len(A),dtype=np.int64)
        res=np.ones(len(A),dtype=bool)
        for j in range(n):
            W=np.where((np.arange(d)[None,:]>=r[:,None]),B[:,:,j],0)
            good=(W!=0).any(axis=1)&res
            res[good&(r==cap)]=False;good&=res
            I=R[good];G=r[I];H=np.argmax(W!=0,axis=1)[I]
            tmp=B[I,G,:].copy();B[I,G,:]=B[I,H,:];B[I,H,:]=tmp
            z=B[I,G,j];P=B[I,G,:]*z[:,None]%3
            vals=B[I,:,j].copy();vals[np.arange(len(I)),G]=0
            B[I,:,:]=(B[I,:,:]-vals[:,:,None]*P[:,None,:])%3
            B[I,G,:]=P;r+=good
        for i in R[res]:
            assert 1<=r[i]<=cap
            yield (int(r[i]),A[i].tolist())

def solve(E,A):
    d,n=len(A[0]),len(A[0][0]);V=Span(E)
    assert len(V.B)==len(E)
    L1=[];L2=[]
    for r,M in classify(E,(d,n)):
        (L1 if r==1 else L2).append(M)
    flatten=lambda M:tuple(v for row in M for v in row)
    B=Span(map(flatten,L1));X=[flatten(M) for M in A]
    assert all(not any(V.rem(x)) for x in X)
    Z=Span([*B.B.values(),*X])
    C=Z.B.keys()-B.B.keys()
    Q={};W=defaultdict(list);na=0
    for M in L2:
        e=B.rem(flatten(M))
        if not any(e):continue
        for x in splits(M):
            l=canon(V.rem(x),3)
            if not any(l):continue
            if l not in Q:Q[l]=Span();W[l]=[]
            if Q[l].add(e):W[l].append([list(flatten(M)),list(x)])
            na+=1
    Y=[B.rem(x) for x in X];test=[]
    for l,P in Q.items():
        rr0=rankp(Y,3);rr=rankp([*P.B.values(),*Y],3)-len(P.B)
        assert rr<=rr0
        test.append((rr,len(P.B),l))
    hil=Counter((a,b) for a,b,l in test)
    rank0=len(Z.B)-len(B.B)
    if not test:best=rank0
    else:best=min(rank0,min(a for a,b,l in test))
    winners=[dict(deficit=a,gain=b,quotient=list(l),secants=W[l])
             for a,b,l in sorted(test) if a==best][:6]
    return dict(shape=[d,n],span_dimension=len(E),rank1_lines=len(L1),rank2_lines=len(L2),
                rank1_span=len(B.B),tensor_residue_deficit=rank0,secant_split_count=na,
                useful_line_extensions=len(Q),best_line_deficit=best,
                line_histogram=sorted([a,b,c] for (a,b),c in hil.items()),winners=winners)

def selftest():
    rr=Random(519);checks=0
    for _ in range(32):
        E=Span([[rr.randrange(3) for _ in range(9)] for i in range(rr.randrange(2,5))])
        B=Span();Ext=defaultdict(list)
        for b,c in product(projvec(3,3),repeat=2):
            x=tuple(a*z%3 for a in b for z in c)
            q=canon(E.rem(x),3)
            if any(q):Ext[q].append(x)
            else:B.add(x)
        row=B.p
        for l in Ext:
            for x in Ext[l]:
                a=next(i for i,z in enumerate(l) if z)
                assert E.rem(x)[a] in (1,2)
        Y=[list(E.B.values())[-1]];A=[matrix(y,3,3) for y in Y]
        out=solve(list(E.B.values()),A)
        rank=rankp([*B.B.values(),*Y],3)-len(B.B)
        assert out['tensor_residue_deficit']==rank and out['rank1_span']==len(B.B)
        expect=[]
        for l,X in Ext.items():
            # Since each outside direction has quotient rank1, kernel is total rank-1.
            b=rankp([*B.B.values(),*X],3)-1
            r=rankp([*B.B.values(),*X,*Y],3)-1-b
            if b>len(B.B):expect.append((r,b-len(B.B)))
        assert out['line_histogram']==sorted([a,b,n] for (a,b),n in Counter(expect).items())
        checks+=1
    return checks

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atom',type=int,required=True);p.add_argument('--modes',type=int,nargs='+',default=(0,1,2))
  p.add_argument('--selftest',action='store_true');a=p.parse_args()
  checks=selftest() if a.selftest else None
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());B=next(x for x in D['optimal_relaxed_partition'] if x['dirty_size']==a.atom)
  ids=B['ids'];Y,A=mk_compact(T,ids);rows=[]
  for k in a.modes:
      E=chart(T,Y,ids,k);O=solve(E,rot(A,k));O['mode']=k;rows.append(O)
      print(a.atom,k,{key:val for key,val in O.items() if key not in ('winners','line_histogram')},flush=True)
  with a.output.open('x') as q:json.dump(dict(format=sh,rank=len(T),atom=a.atom,ids=ids,checks=checks,
      input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest(),results=rows,
      scope='Exact over F3: rank-one span in saturated old pair space and every extension of its residue by a single line.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
