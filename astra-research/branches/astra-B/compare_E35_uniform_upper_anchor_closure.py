"""Uniform Strassen / Winograd partial upper-anchor families with matched lower control."""
from pathlib import Path
import math,json,time,sys
from scout_E35_joint_rectangular_outer_frontier import rank_table,close,RULES,winograd_certificate,support,check
HERE=Path(__file__).resolve().parent

def run(sentinel=False):
 t0=time.monotonic();L=rank_table()
 for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json','B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json'):
    J=json.loads((HERE/f).read_text())
    for k,r,p in J['all_same_stencil_old_updates']:
        k=tuple(k);L[k]=min(L[k],r)
    for P in J['wins']:k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new'])
 for N in json.loads((HERE/'B-E35-C-LOWER-EXACT-LEAF-INVENTORY.json').read_text()):
    k=tuple(sorted(N['shape']));L[k]=min(L[k],N['new'])
 L=close(L);R={};profile=[]
 G0=[]
 for name,T,j in [('Strassen',RULES,0),('Winograd',winograd_certificate()['outer_signs'],5)]:
     Z=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T);check(Z,(2,2,2));G0.append((name,support(Z,(2,2,2)),j))
 for d in range(6,24):
  n=2*d+1;r0=(8*d**3+54*d*d+76*d+9)//3-2*d*(d+1)-4*d-1
  for u in range(1,d-2):
   for q in range(2,n):
    t=min(d-3,q-2);t0C=min(d-3,q-1);m=min(u-1,t);m0=min(u,t0C)
    for name,G,j in G0:
      U=((2*d-2*u,2*d),(2*d,n),(n,n-q))if name=='Strassen'else ((2*d,2*d-2*u),(n,2*d),(n,n-q))
      D=tuple(map(sum,U));K=tuple(sorted(D));A=R.setdefault(K,[L[K],L[K],None,None]);K0=[]
      for V in G:
        K0.append(tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3)))
      assert K0[j]==(2*d,n,n)
      V=G[j];Bholes=[[],[],[]]
      # Exact disjoint rectangle shape check at all breakpoints.
      for i in range(3):
        l=(i+1)%3
        v0=sorted({0,K0[j][i],*(U[i][a]for a,b in V[i]if U[i][a]<K0[j][i])})
        v1=sorted({0,K0[j][l],*(U[l][b]for a,b in V[i]if U[l][b]<K0[j][l])})
        for x,e in zip(v0,v0[1:]):
          for y,f in zip(v1,v1[1:]):
            if not any(x<U[i][a]and y<U[l][b]for a,b in V[i]):Bholes[i].append((x,e,y,f))
      expected=[[],[(2*d,n,n-q,n)]if name=='Strassen'else[],[(n-q,n,2*d-2*u,2*d)]]
      assert Bholes==expected,(d,u,q,name,Bholes,expected)
      rest=sum(L[tuple(sorted(S))]for i,S in enumerate(K0)if i!=j)
      if name=='Strassen':
        base=d*(q+2*u);lower=base+u*t+m*(u+1)+u+1;plain=base+u*t0C+u*m0
      else:
        base=2*d*u;lower=base+2*u*t+m*(u+1)+2*u+1;plain=base+2*u*t0C+u*m0
      extra=0 if not sentinel or u<2 else max(0,u-1 if t>=u else t-2)
      old=rest+r0-(lower+2*u+m)if sentinel else rest+r0-max(plain,lower)
      new=rest+r0-(lower+2*u+m+extra)
      plan=dict(shape=D,widths=U,stencil=name,term=j,d=d,u=u,q=q,local_rank=r0-(lower+2*u+m+extra),old_local=r0-(lower+2*u+m)if sentinel else r0-max(plain,lower),sentinel_bonus=extra,holes=Bholes,other=[(i,S,L[tuple(sorted(S))])for i,S in enumerate(K0)if i!=j])
      if old<A[0]:A[0]=old;A[2]=plan
      if new<A[1]:A[1]=new;A[3]=plan
 L0=L.copy();L1=L.copy()
 for K,(o,n,_,__)in R.items():L0[K]=o;L1[K]=n
 X=close(L0);Y=close(L1);U=sorted((dict(shape=k,old=o,new=n,gain=o-n,recipe=U)for k,(o,n,Q,U)in R.items()if n<o),key=lambda j:(-j['gain'],j['shape']))
 Z=sorted(((K,X[K],Y[K],X[K]-Y[K])for K in X if Y[K]<X[K]),key=lambda j:(-j[-1],j[0]))
 J=dict(scope=('uniform three-colour sentinel over previous upper anchor'if sentinel else 'uniform upper anchor and mixed edge10 over same complete lower-anchor and ordinary guarded C/B controls')+'; same ordinary exact closure; no incidental improvements or literature-global claim',placements=2*sum((d-3)*(2*d-1)for d in range(6,24)),formats=len(R),direct=len(U),changed=len(Z),summed_saved=sum(z[-1]for z in Z),recipes=U,changes=Z,seconds=time.monotonic()-t0)
 (HERE/('B-E35-UNIFORM-TRI-SENTINEL-CLOSURE-cap96.json'if sentinel else 'B-E35-UNIFORM-UPPER-ANCHOR-CLOSURE-cap96.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('recipes','changes')else v[:4]for k,v in J.items()},flush=True)
if __name__=='__main__':run('--sentinel' in sys.argv[1:])
