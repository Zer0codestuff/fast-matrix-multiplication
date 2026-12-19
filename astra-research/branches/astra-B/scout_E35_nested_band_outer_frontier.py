"""Price single-defect rectangles and a nested strong row in deeper uneven outer shells."""
from itertools import product
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from scout_E35_one_defect_outer_frontier import local,r1,RULES,winograd_certificate,support,check

def cost(L,outer,U):
    p,q,_=local(L,outer,U);K=tuple(min(max(U[i][a]for a,b in outer[i]),max(U[i][b]for a,b in outer[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    a0=b0=q;rep=None
    if X[-1]%2 and X[0]>=8 and X[1]==X[2]==X[0]+1:
        d=X[-1]//2;s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3
        def band(k,j,t):
            if j==(k+1)%3:h=max(U[j][b]for a,b in outer[k]if U[k][a]>t)
            else:h=max(U[j][a]for a,b in outer[j]if U[k][b]>t)
            return max(0,K[j]-h)
        for a,b in ((i,j),(j,i)):
            w0=band(a,b,K[a]-1);wC=band(b,s,K[b]-1)
            if not w0:continue
            base=r1(d)-d*(w0+wC)-d*int(wC==2*d)
            for k in range(1,d+1):
                w=band(a,b,K[a]-1-k)
                if not w:break
                m=min(w,d-1);r=base-k*m-k*min(k,m)-m*int(k==d)
                if r<b0:b0=r;rep=dict(shape=K,native_axes=(s,a,b),B_main_width=w0,B_rectangle_width=w,B_extra_rows=k,C_width=wC,rank=r,old=a0)
    return a0,b0,rep

def run():
  start=time.monotonic();L=leaves();base=dict(L)
  for f,U,k0,k1 in [('B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','results','sorted_shape','new'),('B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json','results','sorted_shape','new'),('B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json','results','shape','strong_incidence')]:
    for W in json.loads((HERE/f).read_text())[U]:
        X=tuple(sorted(W[k0]));base[X]=min(base[X],W[k1])
  for W in json.loads((E/'F44-UNIFORM-CROSS-GROUP-PORTFOLIO-cap96.json').read_text())['results']:
    X=tuple(W['shape']);base[X]=min(base[X],W['rank'])
  T=[]
  for f,V in [('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]:
    Q=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in V);check(Q,(2,2,2));T.append((f,support(Q,(2,2,2))))
  P={};count=0
  for d in range(4,24):
    n=2*d+1
    for s,t,w in product(sorted({1,2,max(1,d//4),d//2,d}),range(1,d+1),range(1,d+1)):
      U=((2*d,2*d-s),(n,n-t),(n-w,n));D=tuple(map(sum,U));X=tuple(sorted(D))
      if X[-1]>96:continue
      A=P.setdefault(X,[base[X],base[X],None,None])
      for W in product(*[(V,tuple(reversed(V)))for V in U]):
        for f,Q in T:
          V=[cost(L,R,W)for R in Q];o=sum(a for a,b,c in V);n0=sum(b for a,b,c in V);count+=1
          if o<A[0]:A[0]=o;A[2]=dict(outer=f,widths=W,shape=D)
          if n0<A[1]:A[1]=n0;A[3]=dict(outer=f,widths=W,shape=D,repairs=[dict(j=i,**q)for i,(a,b,q)in enumerate(V)if q])
  V=[]
  for X,(a,b,O,N)in P.items():
    if b<a:V.append(dict(sorted_shape=X,old=a,new=b,gain=a-b,**N))
  V.sort(key=lambda x:(-x['gain'],x['sorted_shape']))
  out=dict(cases=count,shapes=len(P),wins=len(V),results=V,seconds=time.monotonic()-start,scope='same deeper uneven outer shells, old single row double cohorts from E35 and E51 cap96 included')
  (HERE/'B-E35-NESTED-BAND-OUTER-FRONTIER-cap96.json').write_text(json.dumps(out,indent=2)+'\n')
  print({k:v if k!='results'else v[:8]for k,v in out.items()},flush=True)
if __name__=='__main__':run()
