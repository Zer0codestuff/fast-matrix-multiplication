"""Exact binary physical stop supports with 3 and 4 outside neighbors."""
from pathlib import Path
from math import comb
import subprocess,json,itertools
from fmm_a2017_KW25_binary_pin_frontier import enc,basis,rem
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame

def main():
 S,*_=frame();S=list(map(enc,S))
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[enc([decode(w)for w in f])for f in Z[k]]for k in('core_original','core_new')]
 D=[[basis(t[h]for t in V)for h in range(3)]for V in K]
 O=[i for i in range(len(S))if i not in set(Z['moved_old'])]
 res=[{i:[rem(S[i][h],B[h])for h in range(3)]for i in O}for B in D]
 assert res[0]==res[1]
 Q=res[0]
 R=[]
 for k in (3,4):
  s=f'{len(O)} {k}\n'+'\n'.join(' '.join(map(str,(i,*Q[i])))for i in O)+'\n'
  P=subprocess.run(['./fmm_a2022_KW_shell_anchors'],input=s,text=True,capture_output=True,check=True)
  _,checked,_,stops=P.stderr.split();A=[list(map(int,x.split()))for x in P.stdout.splitlines()]
  assert int(checked)==comb(130,k)and len(A)==int(stops)
  # simple independent full support check of all *reported* terminal supports
  for I in A:
   for i in I:
    assert sum(bool(rem(Q[i][h],basis(Q[j][h]for j in I if j!=i)))for h in range(3))<=1
  if k==3:
   # independent coverage census (distinct implementation, no Gray code)
   I1=[]
   for i,j,z in itertools.combinations(O,3):
    V=[Q[i],Q[j],Q[z]];D=[0]*3
    for a in range(3):
     x,y,w=(V[b][a]for b in range(3))
     D[0]+=(x not in (0,y,w,y^w));D[1]+=(y not in (0,x,w,x^w));D[2]+=(w not in (0,x,y,x^y))
    if max(D)<=1:I1.append([i,j,z])
   assert I1==A
  print(k,checked,stops,flush=True)
  R.append(dict(size=k,checked=int(checked),stops=A))
 with Path('FMM-A2022-KW-3-and-4-neighbor-binary-frontier-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
