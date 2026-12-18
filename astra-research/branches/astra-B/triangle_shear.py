"""Choose a low-cost GL2 basis in Astra C's common-output local rank-two block."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import sys,json,gzip,math,hashlib,copy
from rectangular_cse import load
from scheme_source import by_file
from graft_triangle_bridge import canonical,solve

def linear(a,b,x,y):
 c=defaultdict(F)
 for k,v in a:c[k]+=F(v)*x
 for k,v in b:c[k]+=F(v)*y
 return {k:v for k,v in c.items() if v}
def primitive(a):
 t=math.lcm(*(v.denominator for v in a.values()));z=sorted((k,int(v*t)) for k,v in a.items());g=math.gcd(*(v for k,v in z));g*=1 if z[0][1]>0 else -1
 return tuple((k,v//g) for k,v in z),F(g,t)
def check(a,b,A,B,w,W,i,j):
 d=defaultdict(F)
 for AX,BX,Wx,s in ((a,b,w,1),(A,B,W,-1)):
    for q in (i,j):
        for k,c in AX[q]:
            for k2,c2 in BX[q]:d[k,k2]+=s*Wx[q]*c*c2
 assert not any(d.values())

def run(cert,target,grid=6,top=4):
 Prev=json.loads(Path(cert).read_text());old=by_file(Prev['source'])[2];d0,r0,Orig,_,_=load(old);dims,r,X,W,rawsource=load(target);assert dims==d0
 P=[canonical(x) for x in X[2]];pairs=[(i,j) for i in range(r-4,r) for j in range(i+1,r) if P[i][0]==P[j][0]];assert len(pairs)==1
 i,j=pairs[0];za,za0=P[i];zb,zb0=P[j];assert za==zb
 old_index=[{canonical(x)[0]:k for k,x in enumerate(V)} for V in Orig];ss=[{canonical(x0)[0] for x0 in V} for V in X];lost=[[k for k,x in enumerate(V) if canonical(x)[0] not in ss[t]] for t,V in enumerate(Orig[:2])]
 old_rows=[[dict(x) for x in V] for V in Orig[:2]]
 slots0=Prev['slots'];prefs=[next(o for o in reversed(X['gauge_options']) if o['tag']==t) for X,t in zip(slots0,Prev['choices'])]
 old_multiplier=[[F(u)*s for u,s in zip(opts['output_gauges'],X['outputs_signs'])] for X,opts in zip(slots0,prefs)]
 def complexity(t,row):
    z=canonical(row)[0]
    if z in old_index[t]:return 0,0
    R=dict(row);options=[]
    for m in range(1,len(lost[t])+1):
        for P0 in combinations(lost[t],m):
            coeff=solve([old_rows[t][k] for k in P0],R)
            if coeff is None:continue
            xx=[c/old_multiplier[t][k] for k,c in zip(P0,coeff) if c];sc=min(sum(abs(u*c)!=1 for c in xx) for u in {F(1),*(1/abs(c) for c in xx)});
            options.append((len(xx)-1,sc));
        if options and min(sum(x) for x in options)<m:break
    if not options:return len(row)-1,sum(abs(c)!=1 for k,c in row)
    return min(options,key=lambda x:(sum(x),x[0]))
 dirs=sorted({(a,b) for a,b in product(range(-grid,grid+1),repeat=2) if math.gcd(a,b)==1 and (a>0 or a==0 and b>0)})
 cache={};q1=W[i]*za0;q2=W[j]*zb0
 for u,v in dirs:
    aa,f=primitive(linear(X[0][i],X[0][j],u,v));bb,g=primitive(linear(X[1][i],X[1][j],v*q1,-u*q2));cache[u,v]=(aa,f,bb,g,complexity(0,aa),complexity(1,bb))
 LL=[]
 for U,V in combinations(dirs,2):
    u,v=U;x,y=V;det=u*y-v*x
    if not det:continue
    a,aa,b,bb,c1,c2=cache[U];d,dd,e,ee,c3,c4=cache[V];w1=aa*ee/det;w2=-dd*bb/det
    C0=sum(a for a,s in [c1,c2,c3,c4]);C1=sum(b for a,b in [c1,c2,c3,c4]);wt=sum(abs(w)!=1 for w in (w1,w2));score=(C0+C1+wt,C0,C1,abs(w1.numerator)+abs(w2.numerator),abs(det),U,V)
    LL.append((score,U,V,det,w1,w2))
 manifest=Path('BRANCH-SCHEMES.json');meta=json.loads(manifest.read_text());out=Path('sources/triangle-shears');out.mkdir(exist_ok=True)
 for n,(_,U,V,det,w1,w2) in enumerate(sorted(LL)[:top]):
    a,aa,b,bb,_,_=cache[U];d,dd,e,ee,_,_=cache[V];Y=[X0.copy() for X0 in X];Q=W.copy();Y[0][i]=a;Y[0][j]=d;Y[1][i]=e;Y[1][j]=b;Y[2][i]=Y[2][j]=za;Q[i],Q[j]=w1,w2
    w0=W.copy();w0[i]*=za0;w0[j]*=zb0;check(X[0],X[1],Y[0],Y[1],w0,Q,i,j)
    alias=target+'S'+str(n);path=out/(target.split('-')[0]+f'_m{r}_triangle_shear{n}_Q.txt.gz')
    rows=[f'FMMQ1 {" ".join(map(str,dims))} {r}\n']
    for k,w in enumerate(Q):
        row=[str(w.numerator),str(w.denominator)]
        for Z in Y:
            y=Z[k];row.extend([str(len(y)),*(str(t) for ij in y for t in ij)])
        rows.append(' '.join(row)+'\n')
    data=''.join(rows).encode();path.write_bytes(gzip.compress(data,mtime=0))
    meta[alias]=dict(path=str(path),source=path.name,products=r,sha256_uncompressed=hashlib.sha256(data).hexdigest(),
       provenance='astra-C triangle bridge followed by exact GL2 basis adjustment by astra-B',transformation=([list(U),list(V)]),columns=(i,j),rawsource=rawsource,estimated_cost=next(q[0] for q in LL if q[1:3]==(U,V)))
    print(alias,meta[alias]['transformation'],meta[alias]['estimated_cost'],flush=True)
 manifest.write_text(json.dumps(meta,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 6,int(sys.argv[4]) if len(sys.argv)>4 else 4)
