"""Finite ternary-field mixed search near six flagged exact signed products."""
from itertools import product
from pathlib import Path
import argparse,subprocess,json
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import ix

def pack(x):return sum(1<<(j+32*(v<0))for j,v in enumerate(x)if v)
def shift(x,j):return ((x&0xffffffff)<<j)|((x>>32)<<(32+j))
def lin(x):return [(j,1)for j in ix(x&0xffffffff)]+[(j,-1)for j in ix(x>>32)]
def coeff(T):
 D={}
 for z in T:
  for (i,u),(j,v),(k,w) in product(*map(lin,z)):
   p=(i,j,k);D[p]=(D.get(p,0)+u*v*w)%3
 return {x:v for x,v in D.items()if v}
def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=80);a=P.parse_args();d=json.loads(a.source.read_text());I=[0,1,2,3,5,6];T=[]
 for b,j in enumerate(I):
  # Q and F3 both have the same private shape 4×4 after retaining these verified pivot coordinates.
  U=pack([d['u'][j][p]for p in (0,1,2,3)]);W=pack([d['v'][j][p]for p in (0,1,3,4)]);T.append((U,1<<b,W))
 S=[(shift(u,6*k),v<<(9*k)if k<3 else v|(v<<9)|(v<<18),shift(w,6*k))for k in range(4)for u,v,w in T]
 E=coeff(S)
 f=a.out.with_suffix('.txt')
 with f.open('x')as fp:
  print(1,len(S),file=fp)
  for t in S:print(*t,file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a624_mixed_f3',str(a.seconds),'624','90000','29'],stdin=fp,capture_output=True,text=True,timeout=a.seconds+8,check=True)
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();Z=[]
 for i,s in enumerate(L):
  if not s.startswith(('WIN ','RANK_MAX_MIXED ','NEW_MIXED ')):continue
  k,l=s.split();n=int(l);X=[tuple(map(int,t.split()))for t in L[i+1:i+1+n]];assert coeff(X)==E;Z.append(dict(kind=k,rank=n,terms=X))
 print([(z['rank'],z['kind'])for z in Z],flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base_terms=S,results=Z,outcome=[l for l in L if l.startswith(('DONE ','PROFILE '))],scope='Exact F3 plus and flip on the actual signed six-flag tensor (constant output basis change). Any positive 23 is a modular construction only, not a rational lift. Limited search absence not a proof.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
