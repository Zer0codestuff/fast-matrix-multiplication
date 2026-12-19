"""Combine independent high-band cross-group exact substitutions with multilevel ragged width cases."""
from pathlib import Path
from itertools import product
import sys,json,time
from flint import fmpq_mat
from sympy import Matrix
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes
from F40_cross_group_rank_substitution import search,actual,replay,rankfactor,sha
p=Path(__file__).parent;D=p.parent/'astra-D'
def test(J,z,N,Q,W,Price,addone):
   t0=time.time();aw,bw=J['first_two_widths'];ww=z['widths'];G=[Matrix(x)for x in J['G']];G[2]=G[2][:,z['permutation']];A=J['shape'];assert tuple(A)==(sum(aw),sum(bw),sum(ww))
   dims=native_axes(G,N,Q,[aw,bw,ww]);X=[C(g.tolist())for g in G];A0,B0,G0=X;Ia,Ib=A0.inv(),B0.inv();V=[(Ia*N[g][0]*B0)/W[g]for g,j in Q];U=fmpq_mat([[v.entries()[i]for v in V]for i in range(8)]);put=ww+[0];colors=[];delta={};Fits={};coef={};start={}
   for s in range(1,8):
      q=put[s-1]-put[s]
      if not q:continue
      delta[s]=q;M=actual(G[2],N,Q,W,s);coef[s]=M;start[s]=M.copy();K=[[],[]]
      for A0,(a,b) in zip(V,dims,strict=True):
         ac=max(aw[i]for i in range(2)if any(A0[i,k]for k in range(4)));bc=max(bw[i]for i in range(4)if any(A0[k,i]for k in range(2)))
         X=[[Ib[t,j]if q==u else 0 for j,u in product(range(4),range(s))]for t,q in product(range(4),range(s))if b<min(bc,bw[t])];K[0].append(fmpq_mat(X)if X else fmpq_mat(0,4*s))
         X=[[(Ia.inv())[j,t]if q==u else 0 for u,j in product(range(s),range(2))]for q,t in product(range(s),range(2))if a<min(ac,aw[t])];K[1].append(fmpq_mat(X)if X else fmpq_mat(0,s*2))
      Fits[s]=K
   ranks={s:[A.rank()for A in M]for s,M in coef.items()};tot=[sum(delta[s]*R[g]for s,R in ranks.items())for g in range(23)];old=sum(Price[tuple(sorted((*d,w)))]for d,w in zip(dims,tot,strict=True));assert old==z['rank'],(old,z['rank']);initial=old;cnt=0;edits=[]
   while True:
      best=None
      for s in delta:
         if s==7:
            # Keep the ubiquitous full-width bulk unchanged; only ragged tails are in scope.
            continue
         Pr=[[Price[tuple(sorted((*dim,v+delta[s]*(j-r0))))]if v+delta[s]*(j-r0)>0 else 0 for j in range(3)]for dim,v,r0 in zip(dims,tot,ranks[s],strict=True)]
         e,k=search(coef[s],U,Pr,Fits[s],addone);cnt+=k
         if e is None:continue
         v,H=e
         if best is None or v['saving']>best[0]['saving']:best=(v,H,s)
      if best is None:break
      v,H,s=best;edits.append(dict(v,cut=s,depth=delta[s]));
      for g,M in H:
         new=M.rank();tot[g]+=delta[s]*(new-ranks[s][g]);ranks[s][g]=new;coef[s][g]=M
      score=sum(Price[tuple(sorted((*d,w)))]for d,w in zip(dims,tot,strict=True));assert score+v['saving']==old;old=score
   for s in delta:replay(U,coef[s],start[s]);
   Z=dict(shape=J['shape'],old=initial,rank=old,basis=J['basis'],partitions=[aw,bw,ww],permutation=z['permutation'],cuts=delta,groups=dims,changes=edits,final_lens=tot,counts=cnt,sec=time.time()-t0)
   if edits:Z['factors']={s:[(sha(A),sha(B))for A,B in map(rankfactor,coef[s])]for s in delta if s<7}
   print({k:v for k,v in Z.items()if k not in ('groups','changes','factors')},flush=True);return Z

def run():
 dim,f,N,Q,W,_=source();J=[];Price=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));S=sorted(p.glob('F38-MULTILEVEL-CHANNEL-WIDTHS-*46x92x82-allperm1.json'))
 for x in S:
    Z=json.loads(x.read_text());
    if str(Z['basis'])=='164':continue
    J.append(test(Z,Z['cases'][0],N,Q,W,Price,True))
 out=dict(source=f,scope='selected fixed gauges and exact all-width F38 winning plans, greedy joint price across proper strata',results=J);(p/'F43-CROSS-GROUP-MULTILEVEL-TAILS-46x92x82.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
