"""Circuit post-optimization by certified output reassignments among old one/two-node summaries."""
from pathlib import Path
from collections import defaultdict
from argparse import ArgumentParser
import random,json
from audit_D36_ternary313_linear_DAG import expand
from audit_D36_reuse_existing_DAG import encode
from verify_tensor import read,check

def bits(x):
 while x:
   b=x&-x;yield b.bit_length()-1;x^=b

def one(S,R,seeds,passes):
 n=S['source_inputs'];Old=list(map(tuple,S['gates_signed_binary_adds']));V=[0]+[1<<(20*i)for i in range(n)];dep=[0]*(n+1)
 def ref(x):return V[abs(x)]if x>=0 else -V[-x]
 for i,(a,b)in enumerate(Old):V.append(ref(a)+ref(b));dep.append(dep[abs(a)]|dep[abs(b)]|(1<<i))
 H=defaultdict(list)
 for j,v in enumerate(V[1:],1):H[v].append(j);H[-v].append(-j)
 bases=[];G=defaultdict(list)
 for i,u in enumerate(S['outputs_signed_refs']):
     z=ref(u);target=abs(z)
     if not target:continue
     G[target].append((i,u if z>=0 else -u,z>=0))
 for z,Q in G.items():
     data={}
     for u in H[z]:
       x=(dep[abs(u)],0);v=(u,0)
       if x not in data or v<data[x]:data[x]=v
     for a0 in range(1,len(V)):
       for a in (a0,-a0):
         x=z-ref(a)
         for b in H.get(x,()):
           if abs(b)<abs(a):continue
           w=(dep[a0]|dep[abs(b)],1);v=(a,b)
           if w not in data or v<data[w]:data[w]=v
     L=[]
     for (d,k),(a,b) in sorted(data.items(),key=lambda z:(z[0][0].bit_count()+z[0][1],z[0][1])):
       if any(k>=q and e&d==e for e,q,*_ in L):continue
       L.append((d,k,a,b))
     b0=Q[0][1];x0=(dep[abs(b0)],0,b0,0)
     if x0 not in L:L.append(x0)
     bases.append((z,Q,L,L.index(x0)))
 best=len(Old);bestI=[q[-1] for q in bases]
 for seed in range(seeds):
   rand=random.Random(seed*7693+873332);I=bestI.copy()
   N=[0]*len(Old);A=0;used=0
   for idx,(_,_,L,k0)in zip(I,bases,strict=True):
      d,k,*_=L[idx];A+=k;used|=d
      for b in bits(d):N[b]+=1
   for t in range(passes):
      order=list(range(len(bases)));rand.shuffle(order);changes=0
      for j in order:
        _,_,L,_=bases[j];prior=I[j];d0,k0,*_=L[prior];A-=k0
        for b in bits(d0):
           N[b]-=1
           if not N[b]:used^=1<<b
        score=[((d&~used).bit_count()+k,i)for i,(d,k,*_)in enumerate(L)];v0=min(x for x,i in score)
        choices=[i for v,i in score if v<=v0+(1 if t>0 and seed%7==6 and rand.random()<0.03 else 0)]
        i=rand.choice(choices)if len(choices)>1 else choices[0]
        if i!=prior:changes+=1
        I[j]=i;d,k,*_=L[i];used|=d;A+=k
        for b in bits(d):N[b]+=1
      if used.bit_count()+A<best:best=used.bit_count()+A;bestI=I.copy()
      if t>2 and not changes:break
 used=0
 for i,(_,_,L,_)in zip(bestI,bases,strict=True):used|=L[i][0]
 gates=[];rem={i:i for i in range(n+1)}
 def remap(x):return rem[abs(x)]*(1 if x>=0 else -1)
 for i,(a,b)in enumerate(Old):
    if (used>>i)&1:
       gates.append([remap(a),remap(b)]);rem[n+1+i]=n+len(gates)
 out=[0]*len(R)
 for i,(_,Q,L,_)in zip(bestI,bases,strict=True):
    d,k,a,b=L[i]
    if k:gates.append([remap(a),remap(b)]);v=n+len(gates)
    else:v=remap(a)
    for j,u,ispos in Q:out[j]=v if ispos else -v
 J=dict(stage=S['stage'],method='exact old DAG output reassignment',additions=len(gates),source_inputs=n,gates_signed_binary_adds=gates,outputs_signed_refs=out)
 assert expand(J)==R and len(gates)==best
 return J

def run(opt):
 P=Path(opt.input);D=json.loads(P.read_text());Z=[]
 for i,z in enumerate(D['schemes']):
    if opt.select is not None and i not in opt.select:continue
    p=Path(z['source'])
    if not p.exists():p=P.parent/p
    A=json.loads(p.read_text());S=[one(S,R,opt.seeds,opt.passes)for S,R in zip(z['stages'],(A['u'],A['v'],[list(t)for t in zip(*A['w'],strict=True)]),strict=True)]
    shape,T,_,_,sha=read(p);v=check(shape,T,'ZT');assert v['active_products']==313 and v['violations']==0
    q=dict(source=str(p),source_sha256=sha,multiplications=313,stages=S,naive_direct_additions=v['naive_additions_total'],linear_additions=sum(s['additions']for s in S))
    print(i,p.name,[s['additions']for s in z['stages']],[s['additions']for s in S],q['linear_additions'],flush=True);Z.append(q)
 Path(opt.output).write_text(json.dumps(dict(model=D['model'],source_dag=P.name,schemes=Z),indent=2)+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('input');P.add_argument('output');P.add_argument('--seeds',type=int,default=60);P.add_argument('--passes',type=int,default=8);P.add_argument('--select',type=int,nargs='+');run(P.parse_args())
