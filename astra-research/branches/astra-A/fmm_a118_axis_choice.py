"""One-axis-per-slot exact and modular feasibility on one compact atom."""
from fmm_a117_multi_axis_tangent_envelope import *
import z3
from math import prod

def compact(T,ids):
    U,A=mk_compact(T,ids);D=list(map(len,U));V=[]
    for i in ids:
        x=[coord(U[k],primitive(T[i][k])[0]) for k in range(3)]
        assert all(all(a.denominator==1 for a in v) for v in x)
        V.append([tuple(map(int,v)) for v in x])
    return U,A,D,V

def coefficients(D,V):
    Q=[[] for _ in range(prod(D))]
    tags=[]
    for j,u in enumerate(V):
       for k in range(3):
          i,a=(k+1)%3,(k+2)%3
          for p in range(D[k]):
             b=len(tags);tags.append((j,k,p))
             for (c,x),(d,y) in product([(v,w) for v,w in enumerate(u[i]) if w],[(v,w) for v,w in enumerate(u[a]) if w]):
                p0=[0,0,0];p0[k]=p;p0[i]=c;p0[a]=d
                Q[flat(p0,D)].append((b,x*y))
    return Q,tags

def solve(A,D,V,mod,seconds):
    Q,tags=coefficients(D,V)
    if mod:
        solver=z3.SolverFor('QF_BV');width=2
        X=[z3.BitVec(f'x{i}',width) for i in range(len(tags))]
        Y=[z3.BitVec(f'y{i}',width) for i in range(len(V))]
        for x in X+Y:solver.add(z3.ULE(x,z3.BitVecVal(2,width)))
    else:
        solver=z3.Solver()
        X=[z3.Int(f'x{i}') for i in range(len(tags))]
        Y=[z3.Int(f'y{i}') for i in range(len(V))]
        for y in Y:solver.add(y>=0,y<=2)
    solver.set(timeout=seconds*1000)
    for x,(i,k,p) in zip(X,tags):solver.add(z3.Implies(Y[i]!=k,x==0))
    for (i,j,k),rhs in zip(product(*map(range,D)),sum([sum(u,[]) for u in A],[])):
       z=flat((i,j,k),D);W=Q[z]
       if mod:
          W=[(b,t%3) for b,t in W if t%3]
          if not W:
              if rhs%3:solver.add(False)
              continue
          g=max(3,(4*len(W)+2).bit_length())
          terms=[z3.ZeroExt(g-width,X[b])*v for b,v in W]
          eq=z3.URem(sum(terms),z3.BitVecVal(3,g))==rhs%3
       else:
          eq=z3.Sum([v*X[b] for b,v in W])==rhs
       solver.add(eq)
    status=solver.check()
    out=dict(method='bitvector mod3' if mod else 'integer linear equations with one axis selector per old term',
             status=str(status),checked_equations=len(Q),scalar_variables=len(X),timeout_seconds=seconds)
    if status==z3.sat:
       m=solver.model();x=[m.eval(v,model_completion=True).as_long() for v in X];y=[m.eval(v,model_completion=True).as_long() for v in Y]
       for v,(i,k,p) in zip(x,tags):assert (not v) or y[i]==k
       rhs0=sum([sum(u,[]) for u in A],[])
       err=[t-sum(x[j]*c for j,c in w) for t,w in zip(rhs0,Q)]
       assert all(e%3==0 for e in err) if mod else not any(err)
       out['axis_choices']=y;out['witness']=x
       return out,tags
    if status==z3.unknown:out['reason_unknown']=solver.reason_unknown()
    return out,tags

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atom',type=int,required=True);p.add_argument('--seconds',type=int,default=30)
  p.add_argument('--mod',action='store_true');a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());ids=next(v for v in D['all_zero_sum_blocks'] if len(v)==a.atom)
  U,A,d,V=compact(T,ids)
  res,tags=solve(A,d,V,a.mod,a.seconds)
  if not a.mod and res['status']=='sat':
     R=[list(v) for v in V]
     for i,k,p in tags:
         R[i][k]=list(R[i][k])
     for x,(i,k,p) in zip(res['witness'],tags):
         if res['axis_choices'][i]==k:R[i][k][p]=x
     E=[tuple(mix(U[i],t[i]) for i in range(3)) for t in R if all(any(v) for v in t)]
     name=a.output.with_name(a.output.stem+'-FULL-scheme.json')
     render(sh,[t for i,t in enumerate(T) if i not in ids]+E,name)
     res['algorithm']=str(name);res['replacement_count']=len(E)
  with a.output.open('x') as q:json.dump(dict(format=sh,ids=ids,result=res),q,indent=2);q.write('\n')
  print({k:v for k,v in res.items() if k not in ('witness','axis_choices')},flush=True)
if __name__=='__main__':
    from math import prod
    main()
