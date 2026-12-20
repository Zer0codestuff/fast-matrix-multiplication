"""Preserve every old zero and fit new C zeros with exact logical potentials."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random
import gzip,sys,json,time,subprocess,hashlib
from sympy import Matrix,eye
from complete_fmm_crop import rows
from compile_E35_punctured_band_cost import substitute
from install_E51_column_aggregate import normalize,write
from E35_logical_potential_exact import data,certify


def add(A,B,c):
 for i,v in B.items():
    z=A.get(i,0)+c*v
    if z:A[i]=z
    else:A.pop(i,None)

class Eq:
 def __init__(self):self.R={}
 def copy(self):S=Eq();S.R=self.R.copy();return S
 def reduce(self,A,B):
    Y=dict(A);Z=dict(B)
    for i,(V,W)in sorted(self.R.items()):
        c=Y.get(i,0)
        if c:add(Y,V,-c);add(Z,W,-c)
    return Y,Z
 def add(self,A,B):
    Y,Z=self.reduce(A,B)
    if not Y:return -1 if Z else 0
    i=min(Y);q=Y[i];self.R[i]=({j:v/q for j,v in Y.items()},{j:v/q for j,v in Z.items()});return 1
 def solution(self,m):
    X=[{}for _ in range(m)]
    for i,(a,b)in sorted(self.R.items(),reverse=True):
        R=b.copy()
        for j,c in a.items():
            if i!=j:add(R,X[j],-c)
        X[i]=R
    return X

def run(cert,trials=8,mode=2):
 p=Path(cert);J=json.loads(p.read_text());S=tuple(J['shape']);masks=[frozenset(J.get(k+'_holes',[]))for k in 'ABC'];a,b,c=S;d=a//2;assert a==2*d and c==2*d+1 and b in (a,c);m=2*d+1;D0=1 if b==c else 2
 check=Path(f'B-E35-LOGICAL-POTENTIALS-EXACT-d{d}-leg{mode}-defect{D0}.json')
 if not check.exists():certify(d,mode,D0)
 assert json.loads(check.read_text())['verified_exact'];t0=time.monotonic();S2,tag,T=data(d,mode,D0);assert S2==S;D=[]
 G=[Matrix(J[x])if x in J else eye(S[k])for k,x in enumerate(('short_basis_G0','inner_basis_G1','long_basis_G2'))];H=[T.inv().T for T in G]
 def sparse(X):return [tuple((i,F(v))for i,v in enumerate(R)if v)for R in X.tolist()]
 G,H=list(map(sparse,G)),list(map(sparse,H))
 for k,(A,O)in enumerate(T):
    z=(k+1)%3;n=S[k]*S[z];Y=[]
    for i,j in product(range(S[k]),range(S[z])):
        Y.append(tuple((a*S[z]+b,s*t)for a,s in G[k][i]for b,t in H[z][j]if a*S[z]+b not in masks[k]))
    extra=m if k==mode else 0;Y.extend(((n+i,F(1)),)for i in range(extra));T1,O1=substitute(A,O,n+extra,Y);XX=rows(T1);D.append([XX(i)for i in O1])
 n0=S[mode]*S[(mode+1)%3];fixed=Eq();raw=[];C=[];base=0;zC=0;oldgroups=defaultdict(list)
 for j,(A,B,G0)in enumerate(zip(*D,strict=True)):
    G=(A,B,G0);G0=G[mode];others=[G[k]for k in range(3)if k!=mode]
    if not all(others):continue
    X={i-n0:v for i,v in G0.items()if i>=n0};Y={i:v for i,v in G0.items()if i<n0}
    C.append((j,X,Y))
    if not Y:
        assert fixed.add(X,{})>=0;zC+=1
        if X:
            h=X[min(X)];x=tuple((j,v/h)for j,v in sorted(X.items()));oldgroups[x].append(j)
        continue
    base+=1
    if X:raw.append((j,X,{i:-v for i,v in Y.items()}))
 assert base==J['rank'],(base,J['rank']);groups=defaultdict(list)
 for i,X,Y in raw:
    A,B=fixed.reduce(X,Y)
    if not A:continue
    h=A[min(A)];K=(tuple((i,v/h)for i,v in sorted(A.items())),tuple((i,v/h)for i,v in sorted(B.items())));groups[K].append(i)
 L=[(len(v),A,B,v)for (A,B),v in groups.items()];best=(0,[{}for _ in range(m)],[],[]);info=[];rng=Random(62052312);soft=defaultdict(list)
 for i,A,B in raw:
    h=A[min(A)];key=tuple((i,v/h)for i,v in sorted(A.items())),tuple((i,v/h)for i,v in sorted(B.items()));soft[key].append(i)
 Lsoft=[(len(v),A,B,v,False)for (A,B),v in soft.items()]+[(len(v),A,(),v,True)for A,v in oldgroups.items()]
 for t in range(trials):
    issoft=t>=min(4,trials);Z=Eq()if issoft else fixed.copy();sel=[]
    if issoft:
        scales=(1,1,1.,1.4,0.8,1.8,0.55);scale=scales[t%len(scales)]
        W=sorted(Lsoft,key=lambda x:(-x[0]*(scale if x[4] else 1)*(1 if t<6 else 0.8+0.4*rng.random()),rng.random()))
    else:W=sorted([(*x,False)for x in L],key=lambda x:(-x[0],(rng.random()if t else len(x[1])+len(x[2]))))
    for n,A,B,ii,was_old in W:
        if Z.add(A,B)==1:sel.append((n,ii,was_old))
        if len(Z.R)==m:break
    X=Z.solution(m);dead=[];fail=[]
    for j,L0,V in C:
        U=V.copy()
        for i,b in L0.items():add(U,X[i],b)
        if not U and V:dead.append(j)
        if U and not V:fail.append(j)
    if not issoft:assert not fail
    value=len(dead)-len(fail);info.append((len(Z.R),value,sel,len(dead),len(fail)));print('trial',t,'mode',mode,'new',len(dead),'lost',len(fail),'base',base,'free',m-len(fixed.R),flush=True)
    if value>best[0]:best=value,X,dead,fail
 value,X,dead,fail=best;rank=base-value
 O=dict(shape=S,rank=rank,prior=base,phase=mode,formerly_zero_foregone=len(fail),extra_rank_gain=value,source_certificate=p.name,proof=check.name,candidates=len(L),unrestricted_candidates=len(Lsoft),old_zero_constraints=zC,old_zero_rank=len(fixed.R),free=m-len(fixed.R),definitions=[[(i,str(v))for i,v in sorted(A.items())]for A in X],deleted_tags=[tag[i]for i in dead],revived_tags=[tag[i]for i in fail],trials=info,scope='exact cover of each greedily fitted feasible set of potential equations, not proved optimum; uses only the independently proved one-mode freedom',seconds=time.monotonic()-t0)
 if value:
    stem='x'.join(map(str,S))+f'_m{rank}_Q_B-E35-logical-potentials-leg{mode}-from{base}';name=stem+'.txt.gz';h=hashlib.sha256();n=0
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        o=Sink();o.write((' '.join(map(str,('FMMQ1',*S,rank)))+'\n').encode());
        for j,L0,V in C:
          Z=V.copy()
          for i,w in L0.items():add(Z,X[i],w)
          if not Z:continue
          H=[D[k][j]if k!=mode else Z for k in range(3)];F0,Y0=zip(*(normalize(K)for K in H),strict=True);w=F0[0]*F0[1]*F0[2];assert w
          write(o,w,Y0);n+=1
    assert n==rank;raw=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',name,*[f'{k}:{i}'for k,M in enumerate(masks)for i in sorted(M)]],text=True);V=json.loads(raw);assert V['violations']==0
    Path(stem+'.verify.log').write_text(raw);O.update(archive=name,sha256_uncompressed=h.hexdigest(),verification=V,A_holes=sorted(masks[0]),B_holes=sorted(masks[1]),C_holes=sorted(masks[2]));Path(stem+'-certificate.json').write_text(json.dumps(O,indent=2)+'\n')
 p.with_name(p.name.removesuffix('-certificate.json')+f'-logical-potential-cover-leg{mode}.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k not in ('definitions','deleted_tags','trials','A_holes','B_holes','C_holes')},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 8,int(sys.argv[3])if len(sys.argv)>3 else 2)
