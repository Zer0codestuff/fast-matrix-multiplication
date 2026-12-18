"""Screen an entire rational flip pencil using its common saturated one-column span envelope."""
from fmm_a48_residue_quotient_cuts import *
from fmm_a49_residue_obstruction_audit import independent_basis
from fmm_a06_quotient_flip import Elim
from fmm_a08_two_flip_certificate import moddict,oris

def adjoin(z,S,E):
    R=len(S);x=dict(z);depth=0
    while True:
       w,c=E.reduce(packd(x),{R:1})
       if w!=(0,0):return x,depth
       assert c.get(R)==1 and depth<16
       for n,r in c.items():
          if n!=R:addmap(x,S[n],r if r==1 else -1)
       assert x and all(v%3==0 for v in x.values())
       x={i:v//3 for i,v in x.items()};depth+=1

def quotient_witness(s,X,Y,k,i,j,m,n,cut):
    side,A,B,dim,count=cut
    if side==i:
       left,right=X,Y;row,col=m,n
    else:
       left,right=Y,X;row,col=n,m 
    active=[y for x,y in zip(left,right) if sum(u*x[a] for a,u in A)%3 or sum(u*x[a] for a,u in B)%3]
    assert len(active)==count
    W=cokernel(active,col);assert len(W)==dim
    def f(z):
       x,y=[0]*col,[0]*col
       u=dict(A);v=dict(B)
       for l,q in z.items():
          a0,b0=divmod(l,n)
          if side==j:a0,b0=b0,a0
          if a0 in u:x[b0]+=u[a0]*q
          if a0 in v:y[b0]+=v[a0]*q
       return [(sum(x[i]*q for i,q in w.items())%3,sum(y[i]*q for i,q in w.items())%3) for w in W]
    F=[f(v) for v in s]
    return F,f

def coeffs(B,t,q):
    u,v=B.reduce(t,{})
    assert u==(0,0)
    return tuple((-v.get(i,0))%3 for i in range(q))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('cuts',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)]
  J=json.loads(a.cuts.read_bytes());k=J['mode'];i,j=(k+1)%3,(k+2)%3
  X,Y=V[i],V[j];m,n=len(X[0]),len(Y[0])
  P0=[tensor(x,y) for x,y in zip(X,Y)]
  large=Elim([moddict(x) for x in P0],P)
  S,E,O,_=saturation(P0,m*n);F=BitBasis(m*n)
  for v in P0:F.insert(packd(v))
  W=[z for z in S if F.insert(packd(z))[0]]
  q=len(W);assert q==J['coset_dimension']
  G=BitBasis(m*n)
  for h,z in enumerate(W):assert G.insert(O.reduce(packd(z))[0],{h:1})[0]
  aa,bb,cc=sh[k:]+sh[:k]
  Ct=[]
  for u in range(aa):
     for v in range(bb):
        z=packd({(v*cc+t)*(cc*aa)+t*aa+u:1 for t in range(cc)})
        Ct.append(pack(coeffs(G,O.reduce(z)[0],q)+(0,)))
  h=min(len(J['iterations']),12)
  Q=[(quotient_witness(W,X,Y,k,i,j,m,n,a0['cut']),a0['cut']) for a0 in J['iterations'][:h]]
  stats=Counter();res=[]
  for u,v in oris(targets(T),k):
     if time.monotonic()-start>a.seconds:break
     z=tensor(X[v],Y[u])
     w0=large.reduce(moddict(z))[0]
     if not w0:stats['inconclusive_old_span_mod_large_prime']+=1;continue
     z0,depth=adjoin(z,S,E)
     cond=[];M=(1<<(q+1))-1
     for (F,f),tag in Q:
         R0,R1=[],[];R=F+[f(z0)]
         for r in zip(*R):
            R0.append(pack([x for x,y in r]));R1.append(pack([y for x,y in r]))
         L=[linrows(R0,q+1),linrows(R1,q+1),
            linrows([tradd(x,neg(y),M) for x,y in zip(R0,R1)],q+1),linrows([tradd(x,y,M) for x,y in zip(R0,R1)],q+1)]
         cond.append((tuple(sorted(set(L))),tag))
     states,it=eliminate(cond,q+1,4096)
     S0=[]
     for s in states:
       X0=cokernel([vector(x,q+1) for x in s],q+1)
       S0.extend(pack([w.get(z,0) for z in range(q+1)]) for w in X0)
     r=len(linrows(S0,q+1));t=len(linrows(S0+Ct,q+1))
     stats['rational_pencils_screened']+=1
     if t>r:stats['whole_envelope_excluded']+=1
     else:stats['possible_escape_envelopes']+=1
     res.append(dict(orientation=[u,v],saturation_depth=depth,surviving_span=r,span_plus_contraction=t,excluded=t>r))
  out=dict(format=sh,mode=k,rank=len(T),stats=stats,cases=res,
     scope='Whole common rational E+Q(b_q⊗c_p) envelope of every processed oriented elementary flip in the fixed omitted mode. A cutoff in branch processing can only weaken exclusion.')
  with a.out.open('x') as q0:json.dump(out,q0,indent=2);q0.write('\n')
  print(stats,flush=True)
if __name__=='__main__':main()
