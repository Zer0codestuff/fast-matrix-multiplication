"""Price rigorous parametric short-square B-band rebates on the transferred p7 construction."""
from pathlib import Path
from itertools import product
import sys,json,time,subprocess
p=Path(__file__).parent;D=p.parent/'astra-D'
def rb(d,k,w):
    n=min(k,d-4,w)
    if n==0:return 0
    return n*(3*w-1)if w<d else n*(3*d+1)+int(w>=d+1)
def run(cap):
 t0=time.time();K=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)];P=dict(zip(K,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));
 H=json.loads((p/'F48-TRANSFERRED-RANK-PROFILE-PORTFOLIO-cap96.json').read_text());A={k:v for k,v in P.items()if k[-1]<=cap};
 for U in H['results']:
    h=tuple(U['shape']);A[h]=min(A[h],U['rank']);
 for s,n in [((46,57,86),97125),((46,57,84),96258),((46,82,92),140713),((49,84,96),153610),((32,57,64),52500),((32,48,58),41260)]:
    if s[-1]<=cap:A[s]=min(A[s],n)
 def extension(A):
    z=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items());J=subprocess.check_output([D/'audit_E_close.run',str(cap),'pad','allranks'],input=z,text=True);return {tuple(t[:3]):t[3]for t in json.loads(J)}
 R=[];all=[];W=(2,4,4,1,2,10)
 for d in range(5,cap//4+1):
    a=2*d+1;y=2*d
    for k in range(1,d-3):
       x=y-k
       for c in range(1,d):
          q=d-c;g=(2*a,2*x+2*y,7*c+5*q);G=tuple(sorted(g));
          if G[-1]>cap:continue
          leaves=[(tuple(sorted((a,b,2*c+q*j))),W[3*l+j])for l,b in enumerate((x,y))for j in range(3)];cost=sum(P[h]*c for h,c in leaves);Lb=tuple(sorted((a,y,y)));R0=(8*d**3+54*d*d+76*d+9)//3-4*d*(d+1)-6*d-2
          # The stocks used for the two masked group instances must be E35 strong, even if an unrelated lower price exists.
          price=cost-2*P[Lb]+2*R0-rb(d,k,q)-rb(d,k,2*q)
          E=dict(shape=G,orientation=g,params=(a,x,y,c,q),old=cost,old_closed=None,rank=price,removed=[rb(d,k,q),rb(d,k,2*q)],leaf=Lb,leaf_E35=R0,leaves=[(h,c,P[h])for h,c in leaves],gain=None);all.append(E);A[G]=min(A[G],cost)
 A=extension(A);B=A.copy()
 for E in all:
    G=tuple(E['shape']);price=E['rank'];E['old_closed']=A[G];E['gain']=A[G]-price
    if price<B[G]:B[G]=price;R.append(E)
 U=extension(B);S=dict(cap=cap,scope='uniform symbolic E35 B masking, same exact F40 transfer, prior closure of F48 reported winners, named known charts and ALL same-chart unmasked alternatives; no claim of worldwide or masking optimality',direct=len(R),closed=sum(U[k]<v for k,v in A.items()),total=len(all),results=sorted(R,key=lambda z:-z['gain']),all=all,secs=time.time()-t0);(p/f'F67-UNIFORM-BAND-CROSS-GROUP-PORTFOLIO-CONTROLLED-cap{cap}.json').write_text(json.dumps(S,indent=2)+'\n');print({k:v for k,v in S.items()if k not in ('all','results')},sorted(R,key=lambda z:-z['gain'])[:5],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
