"""Pack mutually source-disjoint inconsistent cycles in a fixed rational DAG.

Forbid changing its addition topology but allow arbitrary nonzero signal gauges.
This bounds only local scalings, not all implementations of the forms.
"""
from collections import defaultdict,deque
from fractions import Fraction as F
from pathlib import Path
import sys,json,random

def valu(z,p):
 c=abs(F(z));a,b=c.numerator,c.denominator;v=0
 while a%p==0:a//=p;v+=1
 while b%p==0:b//=p;v-=1
 return v

def graph(X):
 U=[]
 for i,row in X['trace_nodes']:
    if row is None:
        U.append((-1,i,'1',i));continue # input-gauge edge may be relaxed at cost 1
    rec=row if isinstance(row[0],list) else zip(row[::2],row[1::2]);U.extend((u,i,c,u) for u,c in rec)
 return U

def audit(U,X):
 used=set()
 for p,cycle,z in X:
    S=set();A=[];B=[];e=0
    for j,d in cycle:
        assert d in (-1,1);u,v,c,s=U[j];e+=d*valu(c,p);S.add(s);a,b=(u,v) if d==1 else (v,u);A.append(a);B.append(b)
    assert B==A[1:]+A[:1] and e and S==set(z) and not used&S;used.update(S)
 return len(X)

def pack(U,seed,primes=(2,3,5,7,11,13,17,19)):
 rng=random.Random(seed);allowed=set(s for u,v,c,s in U);cert=[];H=defaultdict(list)
 for i,(u,v,c,s) in enumerate(U):H[u].append((v,i,1,s));H[v].append((u,i,-1,s))
 p0=list(primes);rng.shuffle(p0)
 A={p:[valu(c,p) for u,v,c,s in U] for p in p0}
 for h in H.values():rng.shuffle(h)
 vertices=list(H);rng.shuffle(vertices);vertices.insert(0,-1)
 def conflicts(p):
    E=A[p];pot={};P={};O={};rs=[]
    for i in vertices:
        if i in pot:continue
        pot[i]=0;P[i]=[];todo=deque([i]);seen=set()
        while todo:
            x=todo.popleft()
            for y,j,d,s in H[x]:
                if s not in allowed:continue
                z=pot[x]+d*E[j]
                if y not in pot:
                    pot[y]=z;P[y]=P[x]+[(j,d)];todo.append(y)
                elif pot[y]!=z and j not in seen:
                    k=0
                    for a,b in zip(P[x],P[y]):
                        if a!=b:break
                        k+=1
                    cyc=P[x][k:]+[(j,d)]+[(r,-d) for r,d in reversed(P[y][k:])];ss={U[r][3] for r,d in cyc};
                    rs.append((len(ss),ss,cyc));seen.add(j)
    return rs
 for _ in range(20):
    new=0
    for p in p0:
        result=conflicts(p);result.sort(key=lambda z:z[0]);
        for _,s,c in result:
            if s<=allowed:
                cert.append((p,c,sorted(s)));allowed.difference_update(s);new+=1
    if not new:break
 assert audit(U,cert)==len(cert)
 return cert
if __name__=='__main__':
 src=Path(sys.argv[1]);D=json.loads(src.read_text());res=[]
 for t,X in enumerate(D['slots']):
    V=graph(X);cert=max((pack(V,z) for z in range(8)),key=len);print(t,len(cert),flush=True);res.append(cert)
 out=Path('LOWER-'+src.name);out.write_text(json.dumps(dict(source=src.name,disjoint_cycles=res,number=sum(map(len,res))),separators=(',',':'))+'\n')
 print(out, sum(map(len,res)))
