"""One certificate for the full envelope of arbitrary same-mode group reparameterizations."""
from fmm_a63_adaptive_span_envelopes import *

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('cuts',type=Path);p.add_argument('out',type=Path);p.add_argument('--audit',type=Path);a=p.parse_args()
  sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)]
  J=json.loads(a.cuts.read_bytes());k=J['mode'];i,j=(k+1)%3,(k+2)%3
  X,Y=V[i],V[j];m,n=len(X[0]),len(Y[0])
  P0=[tensor(x,y) for x,y in zip(X,Y)]
  allpairs=oris(targets(T),k);G=[tensor(X[v],Y[u]) for u,v in allpairs]
  # Insist on full modular independence of this particular enlarged
  # envelope; otherwise switch to exact sparse rank before making a claim.
  Nc=len(Elim([moddict(x) for x in P0+G],P).hist)
  assert Nc==len(P0)+len(G)
  S,E,_,_=saturation(P0+G,m*n)
  O=BitBasis(m*n)
  for z in P0:O.insert(packd(z))
  W=[z for z in S if O.insert(packd(z))[0]]
  q=len(W)
  O0=BitBasis(m*n)
  for z in P0:O0.insert(packd(z))
  B=BitBasis(m*n)
  for h,z in enumerate(W):assert B.insert(O0.reduce(packd(z))[0],{h:1})[0]
  aa,bb,cc=sh[k:]+sh[:k];Ct=[]
  for u in range(aa):
     for v in range(bb):
        z=packd({(v*cc+t)*(cc*aa)+t*aa+u:1 for t in range(cc)})
        Ct.append(pack(coeffs(B,O0.reduce(z)[0],q)))
  C=[]
  for cut in J['iterations']:
      tag=cut['cut'];F,f=quotient_witness(W,X,Y,k,i,j,m,n,tag)
      R0,R1=[],[];M=(1<<q)-1
      for r in zip(*F):R0.append(pack([x for x,y in r]));R1.append(pack([y for x,y in r]))
      L=[linrows(R0,q),linrows(R1,q),
         linrows([tradd(x,neg(y),M) for x,y in zip(R0,R1)],q),linrows([tradd(x,y,M) for x,y in zip(R0,R1)],q)]
      A=tuple(sorted(set(L)))
      if () not in A:C.append((A,tag))
  if a.audit:
     rec=json.loads(a.audit.read_bytes());h=rec['quotient_witness'];assert len(h)==q
     sl,off=rec['slice_and_value'];z=vector(Ct[sl],q)
     assert sum(x*y for x,y in zip(z,h))%3==off!=0
     eq=pack(h+[2]);states={(eq,)};trace=[]
     # An independent affine goal: no residue satisfying h(x)=1.
     # Every nonzero h-value can be scaled to this value over F_3.
     C.sort(key=lambda t:(sum(3**(q-len(x)) for x in t[0]),t[1]))
     lim=1<<q
     for alt,tag in C:
       N=set()
       for w in states:
          for f in alt:
             L=linrows(w+f,q+1)
             if any((v|u)==lim for v,u in L):continue
             N.add(L)
       if len(N)>15000:continue
       states=N;trace.append(dict(tag=tag,affine_branches=len(N)))
       if not states:break
     assert not states
     with a.out.open('x') as q0:json.dump(dict(mode=k,affine_infeasible=True,checks=trace,witness=h,slice_and_value=[sl,off]),q0,indent=2);q0.write('\n')
     print(k,'independent affine h(x)=1 excluded',len(trace))
     return
  Z,it=eliminate(C,q,4096)
  rows=[]
  for s in Z:
     H=cokernel([vector(x,q) for x in s],q)
     rows.extend(pack([w.get(z,0) for z in range(q)]) for w in H)
  r=len(linrows(rows,q));t=len(linrows(rows+Ct,q))
  D=cokernel([vector(x,q) for x in linrows(rows,q)],q)
  witness=None;fo=None
  for x in D:
     for s,z in enumerate(Ct):
        u=vector(z,q);v=sum(u[i]*z0 for i,z0 in x.items())%3
        if v:
           witness=[x.get(i,0) for i in range(q)];fo=[s,v];break
     if witness:break
  report=dict(quotient_witness=witness,slice_and_value=fo,format=sh,mode=k,envelope_dim=Nc,quotient_dim=q,cross_directions=len(G),
      survivor_span=r,span_plus_contraction=t,whole_envelope_excluded=t>r, cuts=it,
      scope='Every sequence of elementary flips in this single fixed mode stays in the full original common-factor pair envelope. Modes changed during the sequence fall outside this scope.')
  with a.out.open('x') as q0:json.dump(report,q0,indent=2);q0.write('\n')
  print(report,flush=True)
if __name__=='__main__':main()
