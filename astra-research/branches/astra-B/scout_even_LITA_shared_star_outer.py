"""Per-term shared even-LITA star budgets with exact compatible high rectangles."""
from pathlib import Path
from itertools import product
import sys,json,time
from fractions import Fraction as F
from scout_E35_one_defect_outer_frontier import local,leaves,HERE,E,RULES,winograd_certificate,ROOT,read,check,support


def rank_even(n):return (n**3+9*n*n+17*n+12)//3

def rebate_basic(d,k,w):
 if w<d-1:
    k=min(k,w);return 2*k*w,k
 k=min(k,d);anchor_loss=int(k==d)
 if w==d-1:return 2*k*w-anchor_loss,k
 if w==d:return k*(2*d-1)-anchor_loss,k
 if w==2*d:return k*(3*d-1)-anchor_loss,k
 return k*(w+d-1)-max(0,k+w-2*d-1)-anchor_loss,k

def rebate(d,k,w):
 if w<d-1:
    k=min(k,w);return 2*k*w,k
 k=min(k,d);anchor_loss=int(k==d);reverse_boundary=d if k==d else int(k==d-1)
 if w==d-1:return 2*k*w-anchor_loss+reverse_boundary,k
 if w==d:return k*(2*d-1)-anchor_loss+reverse_boundary,k
 if w==2*d:return k*(3*d-1)+k*(k-1)-2*anchor_loss+reverse_boundary,k
 q=w-d-1
 overlap=min(k,q)if k>=3 else max(0,k+q-d)
 return k*(w+d-1)+(k-2)*overlap-anchor_loss+reverse_boundary,k

def leaf(L,G,W,K):
 a,b,_=local(L,G,W);old=b;fine=None
 if K[0]!=K[1]or K[1]!=K[2]or K[0]%2 or K[0]<8:return old,old,None
 n=K[0];d=n//2;p=rank_even(n);H=[];deltas=[]
 for i in range(3):
    z=max((x for x in W[i]if x<n),default=0);deltas.append(n-z)
 for i,T in enumerate(G):
    j=(i+1)%3
    if any(W[i][t]>=n and W[j][u]>=n for t,u in T):continue
    v,k=rebate(d,deltas[i],deltas[j]);p-=v
    if v:H.append((i,k,deltas[j],v))
 if p<old and H:fine=dict(masks=H,rank=p,old=old,leaf=K)
 return old,min(old,p)if H else old,fine

def run(cap=96,limit=0):
 t0=time.monotonic();L=leaves();base=dict(L);old_sources=[]
 for src,key1,key2,key3 in [
   (HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','results','sorted_shape','new'),
   (HERE/'B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json','results','sorted_shape','new'),
   (HERE/'B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json','results','shape','strong_incidence'),
   (E/'F44-UNIFORM-CROSS-GROUP-PORTFOLIO-cap96.json','results','shape','rank'),
   (HERE/'B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json','wins','sorted_shape','new')]:
    Y=json.loads(src.read_text());old_sources.append(src.name)
    for X in Y.get(key1,[]):
        x=X.get(key2,X.get('shape'));z=X.get(key3,X.get('new'));s=tuple(sorted(x));base[s]=min(base[s],z)
 J=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
 S=[]
 for F0 in J:
    f=F0['file'];Q=tuple(F0['shape'])
    if max(Q)>5 or min(Q)<=1:continue
    if f in ('Strassen','Winograd'):
        T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
    else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
    try:check(T,Q)
    except AssertionError:continue
    S.append((f,Q,support(T,Q)))
 print('sources',[(f,Q)for f,Q,G in S],flush=True)
 comps={};cnt=0;hcount=0
 for f,Q,T in (S[:limit] if limit else S):
    oldcnt=cnt;kcnt=hcount;shps=set()
    choices=[(1,2,3)if q==2 else (1,2) for q in Q]
    Hpatterns=product(*(range(1,(1<<q)-1)for q in Q))
    for H in Hpatterns:
        # This prefilter ignores exact widths but guarantees that some
        # leaf can have square local maxima and at least one masked leg.
        valid=[j for j,C in enumerate(T)if all(any(H[a]>>x&1 for x,y in C[a]) and any(H[a]>>y&1 for x,y in C[a-1])for a in range(3)) and any(not any((H[a]>>x)&(H[(a+1)%3]>>y)&1 for x,y in C[a])for a in range(3))]
        if not valid:continue
        for d in range(4,cap//(2*max(Q))+2):
            n=2*d
            Delta=(sorted({*range(1,min(d,7)+1),max(1,d//2),max(1,d-2),d,d+1,d+2,d+max(2,d//4),min(2*d-2,3*d//2)}) if max(Q)==2 else sorted({1,2,max(1,d//2)}))
            for k0 in product(*[Delta]*3):
                W=tuple(tuple(n-int(not(H[a]>>j&1))*k0[a]for j in range(q))for a,q in enumerate(Q))
                D=tuple(map(sum,W));s=tuple(sorted(D))
                if max(D)>cap:continue
                V=[];old=0;new=0
                for j,C in enumerate(T):
                    K=tuple(min(max(W[i][a]for a,b in C[i]),max(W[i][b]for a,b in C[i-1]))for i in range(3))
                    a,b,z=leaf(L,C,W,K);old+=a;new+=b
                    if z:V.append((j,z))
                cnt+=1;hcount+=bool(V);shps.add(s);r=comps.setdefault(s,[base[s],base[s],None,None]);r[0]=min(r[0],old)
                if new<r[1]:r[1]=new;r[3]=dict(outer=f,widths=W,shape=D,repairs=V,old_stencil=old)
    print(f,'cases',cnt-oldcnt,'useful',hcount-kcnt,'shapes',len(shps),'seconds',time.monotonic()-t0,flush=True)
 R=[]
 for x,(a,b,aa,bb) in comps.items():
    if b<a and bb and bb['repairs']:R.append(dict(sorted_shape=x,old=a,rank=b,gain=a-b,**bb))
 R.sort(key=lambda t:(-t['gain'],t['sorted_shape']));D=dict(cap=cap,tested=cnt,affected=hcount,shapes=len(comps),strict=len(R),results=R,source_controls=old_sources,scope='same square-local even masked stencils with/without shared star rules, same old heterogeneous local prices and scoped global tables; only catalog batch max external axis five and sampled two-level width differences',seconds=time.monotonic()-t0)
 (HERE/f'B-EVEN-LITA-SHARED-STAR-MASK-OUTER-cap{cap}-cross{limit or "ALL"}.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in D.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 0)
