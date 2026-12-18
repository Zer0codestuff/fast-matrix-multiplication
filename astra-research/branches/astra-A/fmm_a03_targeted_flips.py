"""Enumerate finite rational flip parameters making a new repeated factor."""
from fmm_a01_extract import *

def coeff(X,Y,targets):
  assert len(X)==len(Y) and len(targets)>0
  i=next(i for i,v in enumerate(X) if v)
  j=next((j for j in range(len(X)) if X[i]*Y[j]!=X[j]*Y[i]),None)
  if j is None:return
  modD=calc_mod(X[i]*Y[j]-X[j]*Y[i]);inv=pow(modD,-1,P) if modD else None
  d=X[i]*Y[j]-X[j]*Y[i]
  A=[calc_mod(x) for x in X];B=[calc_mod(x) for x in Y];mask=sm(X)|sm(Y)
  for Z,C,ids,maskZ in targets:
    if maskZ&mask!=maskZ:continue
    if inv is not None:
      f=(C[i]*B[j]-C[j]*B[i])*inv%P;g=(A[i]*C[j]-A[j]*C[i])*inv%P
      if any((u*f+v*g-w)%P for u,v,w in zip(A,B,C)):continue
    f=(Z[i]*Y[j]-Z[j]*Y[i])/d;g=(X[i]*Z[j]-X[j]*Z[i])/d
    if f and g and add(X,Y,f,g)==Z:yield g/f,ids

def targets(T):
  D=[]
  for k in range(3):
    d=defaultdict(list)
    for i,x in enumerate(T):
      f=next(v for v in x[k] if v);d[sc(x[k],1/f)].append(i)
    D.append([(a,tuple(map(calc_mod,a)),v,sm(a)) for a,v in d.items()])
  return D

def inspect(T):
  D=targets(T);report=Counter();N=set()
  for k,groups in enumerate(D):
    i,j=(k+1)%3,(k+2)%3
    for A,_,rows,_ in groups:
      for p,q in combinations(rows,2):
        for u,v in [(p,q),(q,p)]:
          report['oriented_flips']+=1
          X,Y=T[u][i],T[v][i]
          C=sc(T[u][j],next(z for z in T[u][k] if z))
          E=sc(T[v][j],next(z for z in T[v][k] if z))
          for x,ids in (coeff(X,Y,D[i]) or ()):
            if any(r not in (u,v) for r in ids):N.add((k,u,v,x))
          for x,ids in (coeff(E,C,D[j]) or ()):
            if any(r not in (u,v) for r in ids):N.add((k,u,v,-x))
  report['parameters_with_new_repeat']=len(N)
  return sorted(N),report

def flipped(T,k,p,q,X):
  i,j=(k+1)%3,(k+2)%3
  U=list(T)
  f,g=[next(z for z in U[v][k] if z) for v in (p,q)]
  u,v=list(U[p]),list(U[q]);a=sc(u[k],1/f)
  assert a==sc(v[k],1/g)
  u[k]=v[k]=a;u[j]=sc(u[j],f);v[j]=sc(v[j],g)
  u[i]=add(u[i],v[i],b=X)
  v[j]=add(v[j],u[j],b=-X)
  U[p],U[q]=tuple(u),tuple(v)
  return U

def render(shape,T,path):
  d=dict(n=shape,m=len(T))
  for i,key in enumerate(MODE):d[key]=[[int(v) if v.denominator==1 else str(v) for v in t[i]] for t in T]
  with path.open('x') as q:json.dump(d,q,separators=(',',':'));q.write('\n')

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--neighbors',type=Path);a=p.parse_args()
  shape,T=data(a.input);N,Q=inspect(T)
  if a.neighbors:
    if len(N)>96:raise ValueError('Too many neighbors to save in this pilot')
    a.neighbors.mkdir(exist_ok=True)
    for ix,(k,p,q,X) in enumerate(N):
      render(shape,flipped(T,k,p,q,X),a.neighbors/f'neighbor-{ix:03}.json')
  report=dict(format=shape,rank=len(T),parameters=[[k,p,q,str(x)] for k,p,q,x in N],counts=Q,
              coverage='Any rational lambda introducing a repeated projective direction in a changed mode, among existing external terms')
  with a.output.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
