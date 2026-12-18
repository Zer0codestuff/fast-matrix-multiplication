"""Small axis-exclusivity cores with solver-independent trit certificates."""
from fmm_a118_axis_choice import *
from math import prod

def core(A,D,V):
    Q,tags=coefficients(D,V)
    z=z3.SolverFor('QF_BV');z.set(timeout=30000)
    X=[z3.BitVec(f'x{i}',2) for i in range(len(tags))]
    Y=[z3.BitVec(f'y{i}',2) for i in range(len(V))]
    for x in X+Y:z.add(z3.ULE(x,2))
    names=[z3.Bool(f'slot_{i}') for i in range(len(V))]
    for i,name in enumerate(names):
       z.add(z3.Implies(name,z3.And([z3.Implies(Y[u]!=k,x==0) for x,(u,k,p) in zip(X,tags) if u==i])))
    rhs=sum([sum(u,[]) for u in A],[])
    for W,t in zip(Q,rhs):
        W=[(b,v%3) for b,v in W if v%3]
        if not W:
            if t%3:z.add(False)
            continue
        g=max(3,(4*len(W)+2).bit_length())
        z.add(z3.URem(sum(z3.ZeroExt(g-2,X[b])*v for b,v in W),z3.BitVecVal(3,g))==t%3)
    status=z.check(*names)
    if status!=z3.unsat:return str(status),[]
    P=list(z.unsat_core())
    for x in P.copy():
       Q=[u for u in P if str(u)!=str(x)]
       if z.check(*Q)==z3.unsat:P=Q
    return str(status),sorted(int(str(x).split('_')[-1]) for x in P)

def expected(A,D,V,slots):
    L=list(columns(D,V));t=Trit.enc((flat((i,j,k),D),A[i][j][k]) for i,j,k in product(*map(range,D)))
    c=Counter();E=Trit();pieces=[[[] for _ in range(3)] for j in V]
    for k in range(3):
      for u in range(len(V)):
       p=(sum(D[:k])*len(V))+u*D[k]
       for kk,v in L[p:p+D[k]]:
          assert kk==k
          if u not in slots:E.addbasis(v)
          else:pieces[u][k].append(v)
    tests=0;good=[];proof=[]
    def visit(E,depth,pre):
       nonlocal tests
       allR=Trit();allR.R=E.R.copy()
       for j in slots[depth:]:
          for row in pieces[j]:
             for x in row:allR.addbasis(x)
       if any(allR.reduce(t)):
          v=allR.witness(t)
          assert all(allR.dot(v,x)==0 for x in allR.R.values())
          q=allR.dot(v,t);assert q
          proof.append(dict(prefix=list(pre),pairing=q,dual=list(allR.dec(*v)),covers=3**(len(slots)-depth)))
          return
       if depth==len(slots):good.append(list(pre));return
       for k in range(3):
          R=Trit();R.R=E.R.copy()
          for x in pieces[slots[depth]][k]:R.addbasis(x)
          visit(R,depth+1,(*pre,k))
    visit(E,0,())
    assert len(good)+sum(q['covers'] for q in proof)==3**len(slots)
    return proof,good

def main():
  import sys
  src,pr,out,at=map(str,sys.argv[1:]);P=json.load(open(pr));sh,T=data(Path(src));n=int(at)
  ids=next(v for v in P['all_zero_sum_blocks'] if len(v)==n)
  U,A,D,V=compact(T,ids)
  z,S=core(A,D,V);print(n,z,S,[ids[k] for k in S],flush=True)
  result=dict(format=sh,ids=ids,compact_shape=D,smt_status=z,local_slots=S,scheme_slots=[ids[i] for i in S])
  if z=='unsat' and len(S)<=12:
      pr,good=expected(A,D,V,S);assert not good
      result['trit_prefix_certificates']=pr
      result['complete_independent_check']=True
      result['complete_cases']=sum(x['covers'] for x in pr)
      print(len(pr),result['complete_cases'],flush=True)
  with Path(out).open('x') as q:json.dump(result,q,indent=2);q.write('\n')
if __name__=='__main__':main()
