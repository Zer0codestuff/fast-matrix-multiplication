"""Exact binary CP quotient for low-excess KW 25-core cases.
A rank22/24 candidate is recognized only by the independent reconstruction
of a complete physical 6x6x6 tensor, never by the count alone."""
import itertools as it,json,subprocess
from pathlib import Path
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
from fmm_a1987_KauersWood_667_F2_restriction import inv

def coeffs(pairs,W):
 R={}
 for i,(a,b,c) in enumerate(pairs):
  x=1<<i
  while c:
   j=c.bit_length()-1
   if j not in R:R[j]=c,x;break
   u,v=R[j];c^=u;x^=v
  else:raise AssertionError
 out=[]
 for c in W:
  x=0
  while c:
   j=c.bit_length()-1;u,v=R[j];c^=u;x^=v
  out.append(x)
 return out
def lift(v,F,k,I):
 R={}
 for z in F:
  w=z[k];u=sum((int(w.get(q,0))%2)<<i for i,q in enumerate(I))
  C=sum((int(x)%2)<<j for j,x in w.items())
  while u:
   j=u.bit_length()-1
   if j not in R:R[j]=u,C;break
   a,b=R[j];u^=a;C^=b
  else:assert not C
 assert len(R)==len(I)
 C=0
 while v:
  j=v.bit_length()-1;a,b=R[j];v^=a;C^=b
 return C
def main():
 S,*_=frame();Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[ [decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new')]
 A=json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))
 already={tuple(x['I'])for x in json.load(open('FMM-A2005-KW25-small-exact-pin-geometry-result.json'))if any(o['proof']for o in x['charts'])}
 R=[]
 for row in A['cases']:
  if row['lower']!=24 or tuple(row['extra'])in already:continue
  for u,U in enumerate(row['actual']):
   assert len(U['groups'])==1
   I=U['groups'][0];r=len(I);S0=K[u]+[S[i]for i in row['extra']];F=[S0[i]for i in I];T=tensor(F);W,d=compact(T);M=marginal_pivots(T)
   for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    if d[a]*d[b]>63 or r-1-d[h]>2 or d[a]>10 or d[b]>10:continue
    V=[sum((int(z)%2)<<(t[a]*d[b]+t[b])for t,z in W.items()if t[h]==k)for k in range(d[h])]
    assert rank(V)==d[h]
    s=f'{d[h]} {d[a]} {d[b]} {r-1}\n'+' '.join(map(str,V))+'\n'
    P=subprocess.run(['./fmm_a2007_KW_small_residue_binary_quotient'],input=s,text=True,capture_output=True,check=True)
    head,*ans=P.stdout.splitlines();info=list(map(int,head.split()))
    print(row['extra'],u,'shape',d,'mode',h,'target',r-1,'profile',info,flush=True)
    R.append(dict(I=row['extra'],chart=u,shape=d,mode=h,profile=info,target=r-1))
    if not ans:continue
    X=[list(map(int,q.split()))for q in ans]
    C=coeffs(X,V);G=[]
    for i,(y,z,_)in enumerate(X):
     w0=sum(((v>>i)&1)<<j for j,v in enumerate(C))
     Q=[0]*3
     for k,w in zip((h,a,b),(w0,y,z)):Q[k]=lift(w,F,k,M[k])
     if all(Q):G.append(Q)
    rem=[z for i,z in enumerate(S0)if i not in set(I)]
    U0=[t for i,t in enumerate(S)if i not in set(Z['moved_old']+row['extra'])]+rem
    A0=[[sum((int(v)%2)<<i for i,v in w.items())for w in t]for t in U0]+G
    Y=[[0]*36 for _ in range(36)]
    for x,y,z in A0:
     for i,j in it.product(inds(x),inds(y)):Y[i][j]^=z
    assert all(Y[a][b]==((1<<((b%6)*6+a//6))if a%6==b//6 else 0)for a in range(36)for b in range(36))
    assert len(A0)<=152
    f=Path(f'FMM-A2007-KW-verified-F2-r{len(A0)}.txt')
    with f.open('x')as file:
     file.write(f'6 6 6 {len(A0)}\n')
     for z in A0:file.write(' '.join(map(str,z))+'\n')
    print('EXACT BINARY RESULT',f,flush=True)
    return
 with Path('FMM-A2007-KW-small-residue-binary-quotient-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
