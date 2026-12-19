"""Recompile nearby ternary schemes via exact sums from an existing verified additive DAG."""
from pathlib import Path
from collections import defaultdict
from argparse import ArgumentParser
import random,json
from audit_D36_ternary313_linear_DAG import expand
from verify_tensor import read,check

def encode(t,K=20):return sum(c<<(K*i)for i,c in enumerate(t)if c)

def compile_stage(S,R,seed):
 n=S['source_inputs'];Old=list(map(tuple,S['gates_signed_binary_adds']));V=[0]+[1<<(20*i)for i in range(n)];dep=[0]*(n+1)
 G=Old.copy();U=defaultdict(list)
 def reference(u):return V[abs(u)] if u>=0 else -V[-u]
 def put(a,b):
    v=reference(a)+reference(b)
    G.append((a,b));V.append(v);dep.append(dep[abs(a)]|dep[abs(b)]|(1<<(len(G)-1)))
    j=len(V)-1;U[v].append(j);U[-v].append(-j);return j
 for a,b in Old:V.append(reference(a)+reference(b));dep.append(dep[abs(a)]|dep[abs(b)]|1<<(len(V)-1-(n+1)))
 for j,v in enumerate(V[1:],1):U[v].append(j);U[-v].append(-j)
 want=[encode(q)for q in R];oldout=S['outputs_signed_refs'];assert len(want)==len(oldout)
 output=[None]*len(want);R0=random.Random(seed);seen=0
 # Protect unchanged outputs first; allow existing aliases to reduce their live masks.
 for i,z in enumerate(want):
   if z!=reference(oldout[i]):continue
   j=min(U[z]+[oldout[i]],key=lambda k:(dep[abs(k)].bit_count(),abs(k))) if z else 0
   output[i]=j;seen|=dep[abs(j)]
 todo=[i for i,v in enumerate(output)if v is None]
 R0.shuffle(todo)
 for i in todo:
   z=want[i]
   if not z:output[i]=0;continue
   X=[((dep[abs(j)]&~seen).bit_count(),0,j,0)for j in U.get(z,())]
   best=min(X)if X else (10**9,0,0,0)
   if best[0]>0:
    for a0,v in enumerate(V[1:],1):
      if (dep[a0]&~seen).bit_count()>=best[0]:continue
      for a in (a0,-a0):
         x=z-reference(a)
         for b in U.get(x,()):
            if b==a and reference(a)==0:continue
            w=(dep[a0]|dep[abs(b)])&~seen
            k=(w.bit_count()+1,1,a,b)
            if k<best:best=k
   if best[0]==10**9:
    P=[]
    for j,c in enumerate(R[i],1):
      assert c in (-1,0,1)
      if c:P.append(j*c)
    if not P:out0=0
    else:
       out0=P[0]
       for t in P[1:]:out0=put(out0,t)
   else:out0=put(best[2],best[3])if best[1]else best[2]
   assert reference(out0)==z
   output[i]=out0;seen|=dep[abs(out0)]
 J={i:i for i in range(n+1)};Z=[]
 def tr(x):return J[abs(x)]*(1 if x>=0 else -1)
 for i,(a,b) in enumerate(G):
    if (seen>>i)&1:
       Z.append((tr(a),tr(b)));J[n+1+i]=n+len(Z)
 Y=[tr(x)for x in output]
 T=dict(stage=S['stage'],source_inputs=n,additions=len(Z),gates_signed_binary_adds=Z,outputs_signed_refs=Y,method='reference-DAG exact two-sum retarget')
 assert expand(T)==R
 return T

def do(A,X,P,output,opt):
 J=json.loads(A.read_text());S=J['schemes'][0]['stages'];R=[]
 for p in P:
    X=json.loads(p.read_text());Z=[]
    for i,E in enumerate([X['u'],X['v'],[list(r)for r in zip(*X['w'],strict=True)]]):
       if expand(S[i])==E:
          Z.append(S[i]);continue
       opts=[compile_stage(S[i],E,s)for s in range(opt)]
       Z.append(min(opts,key=lambda x:x['additions']))
    shape,T,_,_,sha=read(p);z=check(shape,T,'ZT')
    assert z['active_products']==313 and not z['violations']
    b=[t['additions']for t in Z]
    R.append(dict(source=str(p),source_sha256=sha,multiplications=313,naive_direct_additions=z['naive_additions_total'],stages=Z,linear_additions=sum(b)))
    print(p.name,z['naive_additions_total'],b,sum(b),flush=True)
 output.write_text(json.dumps(dict(model=J['model'],source_dag=A.name,schemes=R),indent=2)+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('DAG',type=Path);P.add_argument('output',type=Path);P.add_argument('sources',nargs='+',type=Path);P.add_argument('--trials',type=int,default=5)
 a=P.parse_args();do(a.DAG,None,a.sources,a.output,a.trials)
