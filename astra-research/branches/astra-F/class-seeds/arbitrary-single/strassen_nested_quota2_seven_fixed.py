#!/usr/bin/env python3
"""Search q2/k7/(3,2,2) in anchored buckets of named fixed nested centers."""
from pair49_shrink import *
import argparse

def run(T,i,m):
 a,b=(m+1)%3,(m+2)%3;A,B,C=zip(*((t[a],t[b],t[m]) for t in T));r=dict(zip(A,B));s=dict(zip(B,A))
 mat=lambda a,b:sum(b<<(16*j) for j in bits(a));D=[mat(x,y) for x,y in zip(A,B)];W={}
 for j,x in enumerate(D):
  u=1<<j
  while x:
   k=x.bit_length()-1
   if k not in W:W[k]=(x,u);break
   z,v=W[k];x^=z;u^=v
  assert x
 order=sorted(W,reverse=True)
 @lru_cache(maxsize=60000)
 def quo(a,b):
  x=mat(a,b);u=0
  for k in order:
   if x>>k&1:z,v=W[k];x^=z;u^=v
  return x,u
 def rank1(v):
  U=[(v>>(16*j))&65535 for j in range(16)];V=set(U)-{0}
  if len(V)!=1:return None
  b=next(iter(V));return sum(1<<j for j,x in enumerate(U) if x),b
 z=subprocess.run([str(H/'pair49_rank2.run'),'10000000','49'],input=' '.join(map(str,A+B))+chr(10),encoding='utf-8',capture_output=True,check=True)
 _,l,*L=z.stdout.splitlines();assert l.startswith('summary nodes ') and int(l.split()[2])<10000000
 H0={int(u):int(v) for u,v in map(str.split,L)};assert sorted(u for u,rk in H0.items() if rk==1)==[1<<i for i in range(49)]
 G=defaultdict(set)
 for u,k in H0.items():
  if k!=2:continue
  x=xor_words(D[j] for j in bits(u));M=[(x>>(16*j))&65535 for j in range(16)]
  V=list(system_cols(M).values());U=list(system_cols(sum(((y>>j)&1)<<i for i,y in enumerate(M)) for j in range(16)).values());assert len(U)==len(V)==2
  for a,b in product((*U,U[0]^U[1]),(*V,V[0]^V[1])):
   if rank1(x^mat(a,b)) is None:continue
   q,v=quo(a,b)
   if q:G[q].add((a,b,v))
 # Every viable pair has rank-two difference, so endpoints of all viable pairs are already present.
 L=[str(len(G))]
 for q,Y in G.items():
  L.append(' '.join(map(str,[*((q>>(64*k))&((1<<64)-1) for k in range(4)),len(Y),*[v for t in sorted(Y) for v in t]])))
 z=subprocess.run([str(H/'strassen_nested_quota2_seven_fixed.run')],input=chr(10).join(L)+chr(10),encoding='utf-8',capture_output=True,check=True)
 print(i,m,z.stderr.strip().replace('\n','; '),flush=True)
 models=[];cases=0
 for line in z.stdout.splitlines():
  v=list(map(int,line.split()));assert len(v)==21
  Q=[tuple(v[j:j+3]) for j in range(0,21,3)];K=[quo(u,w)[0] for u,w,v in Q]
  assert all(K) and len(set(K))==3 and K[0]==K[1]==K[2] and K[3]==K[4] and K[5]==K[6] and not (K[0]^K[3]^K[5])
  J=[Q[0][2]^Q[1][2],Q[0][2]^Q[2][2],Q[3][2]^Q[4][2],Q[5][2]^Q[6][2],Q[0][2]^Q[3][2]^Q[5][2]]
  # The independent relations represent fields U0,U1,U2,V, with selected exterior C = (U0+V,U0,U1+V,U1,U2+V,U2).
  support=0
  for x in J:support|=x
  ix=list(bits(support));rows={k:sum(((x>>k)&1)<<j for j,x in enumerate(J)) for k in ix}
  def check(I):
    z=[C[k] for k in I];R=[rows[k] for k in I];B={};J0=[]
    for i,r in enumerate(R):
      if len(system_cols([R[j] for j in J0]+[r]))>len(J0):J0.append(i)
      if len(J0)==5:break
    if len(J0)!=5:return
    X=solve_system([R[i] for i in J0],[z[i] for i in J0],5)
    if X is None or len(system_cols(X))<4 or any(xor_words(X[j] for j in bits(r))!=y for r,y in zip(R,z)):return
    dx={k:xor_words(X[j] for j in bits(r)) for k,r in rows.items()}
    ext=[X[0]^X[1]^X[4],X[0],X[1],X[2]^X[4],X[2],X[3]^X[4],X[3]]
    if not all(ext):return
    omitted={k for k,x in dx.items() if C[k]==x}
    if len(omitted)<8:return
    restore=lambda x:tuple(x[(i-m-1)%3] for i in range(3))
    V=[restore((u,v,c)) for (u,v,k),c in zip(Q,ext)]
    V.extend(restore((u,v,z^dx.get(k,0))) for k,(u,v,z) in enumerate(zip(A,B,C)) if z^dx.get(k,0));assert len(V)<=48
    assert xor_words(rank1(*x,shape) for x in V)==goal
    q=member(system_cols(jacobian(V,shape)),residual(V,shape,goal))
    models.append({'terms_mod2':V,'compatible_mod4':q,'omissions':sorted(omitted)})
    print(i,m,'BINARY',len(V),'MOD4',q,flush=True)
  for I in combinations(ix,8):
    cr=[C[k] for k in I]
    if len(system_cols(cr))<4 or len({rows[k] for k in I})!=8:continue
    cases+=1;check(I)
 out={'index':i,'mode':m,'rank_two_pairs':sum(k==2 for k in H0.values()),'exception_count':len(z.stdout.splitlines()),'linear_cases':cases,'lines_check_summary':z.stderr,'models':models}
 (H/f'strassen_nested_quota2_seven_fixed_{i}_{m}.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--ids',type=int,nargs='+',default=[7]);p.add_argument('--mode',type=int,nargs='+',default=[0]);a=p.parse_args()
 F=json.loads((H/'strassen_nested_seed49_5081.json').read_text())
 for i in a.ids:
  for m in a.mode:
    if (H/f'strassen_nested_quota2_seven_fixed_{i}_{m}.json').exists():continue
    run(F[i]['terms_mod2'],i,m)
