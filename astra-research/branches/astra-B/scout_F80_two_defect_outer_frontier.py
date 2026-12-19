"""Read-only pricing of E's F80 two-defect short-A/long-B/C mask theorem on uneven stencils."""
from itertools import product,permutations
from pathlib import Path
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
sys.path.insert(0,str(E))
from scout_E35_one_defect_outer_frontier import local,weak,e35_two,RULES,winograd_certificate,check,support,read,ROOT

def F80(L,T,U):
    p,q,_=local(L,T,U);K=tuple(min(max(U[i][a]for a,b in T[i]),max(U[i][b]for a,b in T[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    best=q;what=None
    if X[-1]%2 and X[0]==X[1]==X[2]-1 and X[2]>=11:
        d=X[-1]//2;long=K.index(X[-1])
        def gap(a,b,t):
            if b==(a+1)%3:
                h=max(U[b][j]for i,j in T[a]if U[a][i]>t)
            else:
                h=max(U[b][i]for i,j in T[b]if U[a][j]>t)
            return max(0,K[b]-h)
        i,j=(long+1)%3,(long+2)%3
        for a,b in ((i,j),(j,i)):
            v=gap(long,a,2*d);u=gap(long,b,2*d)
            for k in range(1,d-3):
                w=gap(a,b,2*d-k)
                if w<k:break
                r=min(v,k)
                for w0 in range(k,min(w,d-1)+1):
                    # A columns and B rows are both tails; choose disjoint supporting
                    # subsets inside their union of length max(u,w).
                    u0=u-max(0,w0-max(0,w-u))
                    assert u0>=0
                    g=k*(3*w0-1)+d*v-r*(w0-1)+int(w0==d-1)*(k-r)+weak(d,u0)
                    z=e35_two(2*d+1)-g
                    if z<best:
                        best=z;what=dict(shape=K,native_axes=(a,b,long),A_rows=k,A_cols=w0,C_width=v,overlap=r,B_width=u0,physical_A_width=w,physical_B_width=u,prior=q,rank=z)
    return q,best,what
def run():
    t0=time.monotonic();L=leaves();base=dict(L)
    P0=HERE/'B-MASK-PROJECTION-MATCHED-PRIOR-cap96.txt'
    if P0.exists():
        K=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)]
        base={k:min(base[k],int(r))for k,r in zip(K,P0.read_text().split(),strict=True)}
    for f,U in [('B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','results'),('B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json','results'),('B-E35-NESTED-BAND-OUTER-FRONTIER-cap96.json','results')]:
        for W in json.loads((HERE/f).read_text())[U]:
            s=tuple(W['sorted_shape']);base[s]=min(base[s],W['new'])
    T=[]
    for f,V in [('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]:
        Q=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in V);check(Q,(2,2,2));T.append((f,support(Q,(2,2,2))))
    best={};cases=0
    for d in range(5,24):
      n=2*d+1
      for a,b,c in product(range(1,min(d-3,5)),(1,2,min(6,d-1)),(1,2,min(7,d-1))):
        V=((2*d,2*d-a),(2*d,2*d-b),(n,n-c));D=tuple(map(sum,V));S=tuple(sorted(D))
        row=best.setdefault(S,[base[S],base[S],None,None])
        for W in product(*[(U,tuple(reversed(U)))for U in V]):
          for f,U in T:
            R=[F80(L,M,W)for M in U];old=sum(a for a,b,c in R);new=sum(b for a,b,c in R);cases+=1
            if old<row[0]:row[0]=old;row[2]=dict(shape=D,widths=W,source=f)
            if new<row[1]:row[1]=new;row[3]=dict(shape=D,widths=W,source=f,repair=[dict(j=i,**q)for i,(a,b,q)in enumerate(R)if q])
    P=[dict(sorted_shape=S,old=a,new=b,gain=a-b,**Y)for S,(a,b,X,Y)in best.items()if b<a]
    P.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
    Q=dict(scoped_shapes=len(best),cases=cases,improved=len(P),results=P,seconds=time.monotonic()-t0,scope='read-only use of E F77/F80 atop B strong band compiler; same uneven Strassen and Winograd partition sets, conservative disjoint subset optimization')
    (HERE/'B-F80-TWO-DEFECT-OUTER-FRONTIER-cap96.json').write_text(json.dumps(Q,indent=2)+'\n')
    print({k:v if k!='results'else v[:8]for k,v in Q.items()},flush=True)
if __name__=='__main__':run()
