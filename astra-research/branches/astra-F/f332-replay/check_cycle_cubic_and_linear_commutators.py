from pathlib import Path
from fractions import Fraction as Q
import sys,json,io
from contextlib import redirect_stdout
B=Path(__file__).resolve().parents[1]
sys.dont_write_bytecode=True
sys.path.insert(0,str(B/'f331-replay'))
with redirect_stdout(io.StringIO()):
 from check_two_component_cubic_pole import build

def linear(N,E,i,j,r,c):
    # [N_i,E_j]+[E_i,N_j] at (r,c), computed by sparse matrix units.
    a,b=N[i];x,y=N[j]
    return (int(r==a)*E[j][b][c]-E[j][r][a]*int(c==b) +
            E[i][r][x]*int(c==y)-int(r==x)*E[i][y][c])
def fixture(h):
    core=[(i,h+j)for i in range(h)for j in (i,(i+1)%h)]
    aB=2*h;bB=2*h+1;N=core+[(aB,bB)]
    D=2*h+2;J=len(N)-1
    V=list(range(h,2*h))+[bB];U=list(range(h))+[aB]
    E=[[[Q(((i+2)*(r+7)*(c+1)+23*r+17*c+i*c*r)%97-48,97)for c in range(D)]
        for r in range(D)]for i in range(len(N))]
    checks=0
    for i,(a,b) in enumerate(core):
       for d in V:
        f=next(j for j,(aa,bb)in enumerate(N)if bb==d and aa!=a)
        a0=N[f][0]
        for c in U:
           assert linear(N,E,f,i,a0,c)==E[i][d][c];checks+=1
    for d in range(h,2*h):
       f=next(j for j,(aa,bb)in enumerate(core)if bb==d);a0=core[f][0]
       for c in U:
          assert linear(N,E,f,J,a0,c)==E[J][d][c];checks+=1
    for c in range(h):
       f=next(j for j,(aa,bb)in enumerate(core)if aa==c);bb=core[f][1]
       assert linear(N,E,f,J,bB,bb)==-E[J][bB][c];checks+=1
    return checks
X=[]
for h in (2,3,4,5):
    n=fixture(h)
    E=[(i,j)for i in range(h)for j in (i,(i+1)%h)]
    R=[build(h,h,E,1,1,[(0,0)],Q(1,2**k))for k in (3,6)]
    assert all(r['physical']==r['count']==2*h+2 for r in R)
    X.append(dict(h=h,commutator_probes=n,exact_tapes=R))
print(json.dumps(dict(status='PASS',cases=X,number_probes=sum(x['commutator_probes']for x in X)),indent=2))
