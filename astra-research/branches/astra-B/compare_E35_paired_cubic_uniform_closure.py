"""Exact geometric propagation of the full paired C cubic mask and compatible B band."""
from pathlib import Path
import math,json,time,sys
from scout_E35_joint_rectangular_outer_frontier import rank_table,close,RULES,winograd_certificate,support,check
HERE=Path(__file__).resolve().parent

def run(asymmetric=False):
 start=time.monotonic();L=rank_table();basecount=0
 for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json','B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json'):
    J=json.loads((HERE/f).read_text())
    for k,r,p in J['all_same_stencil_old_updates']:
        k=tuple(k);L[k]=min(L[k],r)
    for P in J['wins']:k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new'])
 for N in json.loads((HERE/'B-E35-C-LOWER-EXACT-LEAF-INVENTORY.json').read_text()):
    k=tuple(sorted(N['shape']));L[k]=min(L[k],N['new'])
 for Q in ('B-E35-PARTIAL-ANCHOR-101874-EXACT-INVENTORY.json','B-E35-UPPER-ANCHOR-164214-EXACT-INVENTORY.json','B-E35-UPPER-ANCHOR-164213-EXACT-INVENTORY.json'):
    p=HERE/Q
    if p.exists():
        for N in json.loads(p.read_text()):k=tuple(sorted(N['shape']));L[k]=min(L[k],N['new'])
 L=close(L);R={};checked=[]
 Gs=[]
 for name,T,j in [('Strassen',RULES,0),('Winograd',winograd_certificate()['outer_signs'],5)]:
     Z=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T);check(Z,(2,2,2));Gs.append((name,support(Z,(2,2,2)),j))
 for d in range(5,24):
  n=2*d+1;rOdd=(8*d**3+54*d*d+76*d+9)//3;r1=rOdd-2*d*(d+1)-4*d-1;r2=rOdd-4*d*(d+1)-6*d-2
  for u in range(3,d):
   for q in range(u+1 if asymmetric else 2*u,n):
    m0a=min(u,q-u);Q0=u+m0a;e0=int(m0a>=2);e3=int(m0a==u)
    delta0=2*d*u+2*math.comb(Q0,3)+3*u*u+6*u*m0a-m0a*m0a-4*u-2*m0a-3-2*e3+e0
    for name,G,j in Gs:
     for defects in (1,2):
      W=((2*d-2*u,2*d),(2*d,n if defects==1 else 2*d),(n,n-q))if name=='Strassen'else ((2*d,2*d-2*u),(n if defects==1 else 2*d,2*d),(n,n-q))
      D=tuple(map(sum,W));K=tuple(sorted(D));A=R.setdefault(K,[L[K],L[K],None,None]);K0=[]
      for V in G:K0.append(tuple(min(max(W[i][a]for a,b in V[i]),max(W[i][b]for a,b in V[(i+2)%3]))for i in range(3)))
      assert K0[j]==(2*d,n if defects==1 else 2*d,n);V=G[j];holes=[[],[],[]]
      for i in range(3):
       l=(i+1)%3
       v0=sorted({0,K0[j][i],*(W[i][a]for a,b in V[i]if W[i][a]<K0[j][i])})
       v1=sorted({0,K0[j][l],*(W[l][b]for a,b in V[i]if W[l][b]<K0[j][l])})
       for x,e in zip(v0,v0[1:]):
        for y,f in zip(v1,v1[1:]):
         if not any(x<W[i][a]and y<W[l][b]for a,b in V[i]):holes[i].append((x,e,y,f))
      paired=name=='Strassen'and defects==1
      bx=q if paired else 0
      expected=[[],[(2*d,n,n-q,n)]if paired else [],[(n-q,n,2*d-2*u,2*d)]]
      assert holes==expected,(d,u,q,name,defects,holes,expected)
      rest=sum(L[tuple(sorted(S))]for i,S in enumerate(K0)if i!=j)
      ov=(u-1)*(Q0-1);ovc=(u-1)*(Q0-1)
      delta=delta0+(d*bx-ov if paired else 0)-(ovc+m0a*e0+d if defects==2 else 0)
      base=r1 if defects==1 else r2
      # Strong previous same-geometry anchors, sentinels, and stacks; for two defects
      # use the known upper bound as if the larger one-defect packet survived the second cut.
      # This cannot make the measured improvement larger than comparing to exact known recipes.
      if defects==1:
       best_old=0;t=min(d-3,q-2);t0=min(d-3,q-1)
       for z in range(1,min(d-2,u)+1):
        m=min(t,z-1);m0=min(t0,z);up=min(d,2*u-z)
        base_old=d*(2*u+bx)
        regular=z*t0+z*m0 if paired else 2*z*t0+z*m0
        anchor= z*t+m*(z+2)+z+1 if paired else 2*z*t+m*(z+2)+2*z+1
        anchor+=up+min(up,z)
        if z>=2:anchor+=max(0,z-1 if t>=z else t-2)
        best_old=max(best_old,base_old+max(anchor,regular))
      else:
       best_old=2*d*u+(2*u)*(6*u+1)
      if asymmetric:
       for z in range(3,min(u,q//2)+1):
        diag=2*d*z+2*z*(z-1)*(z-2)+4*math.comb(z,3)+12*z*z-10*z-4
        diag+=(d*bx-(z-1)*(2*z-1)if paired else 0)
        if defects==2:diag-=(z-1)*(2*z-1)+z+d
        best_old=max(best_old,diag)
      old=rest+min(L[tuple(sorted(K0[j]))],base-best_old);new=rest+base-delta;basecount+=1
      plan=dict(shape=D,widths=W,stencil=name,term=j,d=d,u=u,m=m0a,q=q,C_paired_rows=Q0,defects=defects,local_rank=base-delta,prior_local=base-best_old,holes=holes,other=[(i,S,L[tuple(sorted(S))])for i,S in enumerate(K0)if i!=j])
      if old<A[0]:A[0]=old;A[2]=plan
      if new<A[1]:A[1]=new;A[3]=plan
 L0=L.copy();L1=L.copy()
 for K,(o,n,_,__)in R.items():L0[K]=o;L1[K]=min(o,n)
 X=close(L0);Y=close(L1);U=sorted((dict(shape=k,old=o,new=n,gain=o-n,recipe=U)for k,(o,n,Q,U)in R.items()if n<o),key=lambda j:(-j['gain'],j['shape']))
 Z=sorted(((K,X[K],Y[K],X[K]-Y[K])for K in X if Y[K]<X[K]),key=lambda j:(-j[-1],j[0]))
 J=dict(scope=('asymmetric m upper rows, incremental versus the symmetric price. 'if asymmetric else '')+'uniform paired cubic C and compatible B (one defect) or pure C (second defect). Same scope of ordinary exact crop/split/tensor closure and older guarded C/B/anchor prices; deliberately optimistic two-defect control; no incidental improvements or literature-global claim',placements=basecount,formats=len(R),direct=len(U),changed=len(Z),summed_saved=sum(z[-1]for z in Z),recipes=U,changes=Z,seconds=time.monotonic()-start)
 (HERE/('B-E35-PAIRED-CUBIC-ASYMMETRIC-CLOSURE-cap96.json'if asymmetric else 'B-E35-PAIRED-CUBIC-UNIFORM-CLOSURE-cap96.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('recipes','changes')else v[:4]for k,v in J.items()},flush=True)
if __name__=='__main__':run('--asymmetric' in sys.argv[1:])
