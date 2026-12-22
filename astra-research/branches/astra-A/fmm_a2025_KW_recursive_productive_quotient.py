"""Exact binary discovery in the A2023 terminal three/four-helper supports."""
from pathlib import Path
import math,subprocess,json,argparse
from itertools import product
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2018_KW25_binary_full_shell import tensor,compact,slices
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
from fmm_a2007_KW_small_residue_binary_quotient import coeffs

def cut_axes(W):
 pivots=[];B=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3
  H={k:p for p,k in enumerate(sorted({(i[a],i[b])for i in W}))}
  D={};C={}
  for t in W:
   q=H[t[a],t[b]]
   D[t[h]]=D.get(t[h],0)^(1<<q)
   C[q]=C.get(q,0)^(1<<t[h])
  E={};L=[]
  for k,x in sorted(D.items()):
   while x:
    u=x.bit_length()-1
    if u not in E:E[u]=x;L.append(k);break
    x^=E[u]
  P={}
  for v in C.values():
   s=sum((v>>j&1)<<i for i,j in enumerate(L))
   while s:
    u=s.bit_length()-1
    if u not in P:P[u]=s,v;break
    t,c=P[u];s^=t;v^=c
   else:assert not v
  assert len(P)==len(L)
  pivots.append(L);B.append(P)
 return pivots,B

def full_lift(B,h,v):
 q=0
 while v:
  i=v.bit_length()-1;s,t=B[h][i];v^=s;q^=t
 return q

def make_coeff(F,d,h,ans,V):
 h0,h1=(h+1)%3,(h+2)%3
 P=[]
 for l in ans:
  x=sum(int(w)<<(64*i)for i,w in enumerate(l.split()))
  u=z=0
  for i in range(d[h0]):
   w=(x>>(i*d[h1]))&((1<<d[h1])-1)
   if w:
    assert not z or z==w
    u|=1<<i;z=w
  assert u and z
  P.append((u,z,x))
 C=coeffs(P,V);B=cut_axes(tensor(F))[1];G=[]
 for i,(y,z,_) in enumerate(P):
  w=sum(((v>>i)&1)<<j for j,v in enumerate(C))
  q=[0]*3
  for k,x in zip((h,h0,h1),(w,y,z)):q[k]=full_lift(B,k,x)
  if all(q):G.append(q)
 assert tensor(F)==tensor(G)
 return G

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--limit',type=int,default=32)
 P.add_argument('--budget',type=int,default=12000000)
 P.add_argument('--start',type=int,default=0)
 P.add_argument('--output',default='FMM-A2025-KW-recursive-productive-first-pilot-result.json')
 P.add_argument('--short-first',action='store_true')
 Q=P.parse_args()
 S,*_=frame();S=list(map(enc,S))
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[enc([decode(w)for w in f])for f in Z[k]]for k in('core_original','core_new')]
 A=json.load(open('FMM-A2023-KW-3-and-4-neighbor-binary-targets-result.json'))
 O=[]
 J=[(x['I'],c)for w in A for x in w['records']if not x['charts'][-1]['proof']for c in x['charts']if not c['proof']]
 J.sort(key=lambda t:(len(t[1]['rest'])-max(t[1]['shape']),len(t[1]['rest']),len(t[0]),sum(t[1]['shape']),t[0],t[1]['chart']))
 if Q.short_first:J.sort(key=lambda t:(len(t[1]['rest']),len(t[1]['rest'])-max(t[1]['shape']),len(t[0]),sum(t[1]['shape']),t[0],t[1]['chart']))
 jj=0;Done={}
 for I,c in J:
  S0=K[c['chart']]+[S[i]for i in I];F=[S0[i]for i in c['rest']];T=tensor(F);W,d=compact(T);r=len(F)
  h=max(range(3),key=lambda j:(d[j],-(d[(j+1)%3]*d[(j+2)%3])))
  V,m,k=slices(W,d,h);s=r-1-d[h]
  if not (0<=s<=4 and len(V)<=18 and m*k<256):continue
  # Literal coordinate duplicates are memoized; no assertion of broader
  # isomorphism is needed.
  raw=tuple((d[h],m,k,s,Q.budget,*(t for x in V for t in ((x>>(64*i))&((1<<64)-1)for i in range(4)))))
  if raw in Done:continue
  Done[raw]=True
  jj+=1
  if jj<=Q.start:continue
  ss=' '.join(map(str,raw))+'\n'
  p=subprocess.run(['./fmm_a2025_KW_recursive_productive_quotient'],input=ss,text=True,capture_output=True,check=True)
  head,*ans=p.stdout.splitlines();info=list(map(int,head.split()))
  R=dict(tested=[I,c['chart']],r=r,d=d,mode=h,profile=info);O.append(R);print(R,flush=True)
  if ans:
   G=make_coeff(F,d,h,ans,V)
   A0=[z for i,z in enumerate(S)if i not in set(Z['moved_old']+I)]+[z for i,z in enumerate(S0)if i not in set(c['rest'])]+G
   target={(6*i+j,6*j+k,6*k+i)for i,j,k in product(range(6),repeat=3)}
   assert tensor(A0)==target and len(A0)<=152
   f=Path(f'FMM-A2025-KW-verified-F2-r{len(A0)}.txt')
   with f.open('x')as file:
    file.write(f'6 6 6 {len(A0)}\n')
    for z in A0:file.write(' '.join(map(str,z))+'\n')
   print('EXACT BINARY RESULT',f,flush=True);break
  if len(O)>=Q.limit:break
 with Path(Q.output).open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
