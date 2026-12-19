"""Conservative projective-contact and integer lift for new E14 seeds in the 4-core macro."""
from pathlib import Path
from itertools import product,permutations
import argparse,json,collections,hashlib,math
from fmm_a507_integer_macro_linear_lift_independent import expand

def gauge(g,t):
 i,j,k,e,f,h=g;u,v,w=t
 return (tuple(e[a]*h[s]*u[2*i[a]+k[s]]for a,s in product(range(3),range(2))),
         tuple(e[a]*f[b]*v[3*i[a]+j[b]]for a,b in product(range(3),repeat=2)),
         tuple(f[b]*h[s]*w[2*j[b]+k[s]]for b,s in product(range(3),range(2))))
def norm(x):
 c=math.gcd(*map(abs,x));sg=1 if next(e for e in x if e)>0 else -1
 return tuple(sg*t//c for t in x)

def main():
 P=argparse.ArgumentParser();P.add_argument('local',type=Path);P.add_argument('lift',type=Path);P.add_argument('out',type=Path);P.add_argument('--all-signs',action='store_true');a=P.parse_args()
 d=json.loads(a.local.read_text());A=json.loads(a.lift.read_text());O=json.loads(Path(A['base']).read_text());Q=json.loads(Path(A['source']).read_text());N=len(Q['cores']);D=[[[int(p)for p in x]for x in r]for r in A['global_lift']]
 M=[(tuple(d['u'][j]),tuple(d['w'][j][3*b+a]for a,b in product(range(3),repeat=2)),tuple(d['v'][j][3*s+b]for b,s in product(range(3),range(2))))for j in range(15)];E=expand(M)
 assert len(E)==18 and set(E.values())=={1}
 R=list(zip(*(O[x]for x in 'uvw')));L=set(u for q in Q['cores']for u in q['slots']);anchors=[tuple(tuple(z)for z in t)for i,t in enumerate(R)if i not in L]
 raw_add=sum(sum(abs(y)>0 for y in z)-1 for t in R for z in t)
 anchors_P=[tuple(norm(w)for w in t)for t in anchors]
 ax=[set(t[k]for t in anchors_P)for k in range(3)]
 axp=[{(t[i],t[j])for t in anchors_P}for i,j in [(0,1),(0,2),(1,2)]]
 def mapped():
  # original physical factors are (macro axis2, macro axis1, macro axis0)
  V=[[]for _ in range(4)]
  for b in range(4):
   W=D[2][6*b:6*b+6];U=D[0][6*b:6*b+6]
   V0=D[1][9*b:9*b+9]if b<3 else [list(map(sum,zip(*(D[1][j+9*h]for h in range(3)))))for j in range(9)]
   V[b]=[list(zip(*W)),list(zip(*V0)),list(zip(*U))]
  return [[[([0]*len(A),[(p,t[j])for p,t in enumerate(A)if t[j]]) if j==0 else ([(p,t[j])for p,t in enumerate(A)if t[j]]) for j in range(len(A[0]))] for A in b] for b in V]
 maps=mapped()
 def mv(D,z):
  R=D[0][0].copy();
  for v,c in zip(z,[D[0][1]]+D[1:]):
   if v:
    for i,w in c:R[i]+=v*w
  return tuple(R)
 def score(Y):
  V=[tuple(norm(w)for w in t)for t in Y]
  hits=sum(w in ax[k]for t in V for k,w in enumerate(t))
  pair=sum((t[i],t[j])in axp[k]for t in V for k,(i,j)in enumerate([(0,1),(0,2),(1,2)]))
  add=sum(sum(bool(y)for y in z)-1 for t in Y for z in t)
  maxabs=max(abs(x)for t in Y for z in t for x in z)
  return [pair,hits,add,maxabs]
 L0=[];B=[];S=[]
 perms=list(permutations(range(3)));perms2=[(0,1),(1,0)];sg3=[(1,)*3]if not a.all_signs else [(1,*x)for x in product((1,-1),repeat=2)];sg2=[(1,1)]if not a.all_signs else [(1,1),(1,-1)]
 G=list(product(perms,perms,perms2,sg3,sg3,sg2))
 for k in range(4):L0.append([])
 for g in G:
  Z=[gauge(g,t)for t in M]
  for k in range(4):
   Y=[(mv(maps[k][0],w),mv(maps[k][1],v),mv(maps[k][2],u))for u,v,w in Z]
   q=score(Y);L0[k].append((q,g,Y,Z))
 for k,z in enumerate(L0):
  lo=min(z,key=lambda z:(z[0][2],-z[0][1],z[0][3]))
  C=max(z,key=lambda z:(z[0][0],z[0][1],-z[0][2],-z[0][3]));B.append(lo);S.append(C)
  assert expand(lo[2])==expand([R[j]for j in Q['cores'][k]['slots']]);assert expand(C[2])==expand([R[j]for j in Q['cores'][k]['slots']]);
  print(k,len(z),lo[0],C[0],flush=True)
 M0=expand(R);out=[]
 for tag,L1 in [('least-raw',B),('maximum-contacts',S)]:
  Y=anchors+[t for q,g,y,z in L1 for t in y]
  assert len(Y)==313 and expand(Y)==M0
  path=a.out.with_name(a.out.stem+f'-{tag}-INTEGER-EXACT.json')
  with path.open('x')as fp:json.dump(dict(n=O['n'],m=313,**{v:[x[i]for x in Y]for i,v in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  out.append(dict(tag=tag,path=str(path),raw_add=sum(sum(bool(y)for y in z)-1 for t in Y for z in t),maxabs=max(abs(x)for t in Y for z in t for x in z),sha=hashlib.sha256(path.read_bytes()).hexdigest(),selected=[dict(score=q,gauge=g,local=z)for q,g,y,z in L1]))
 with a.out.open('x')as fp:json.dump(dict(local=str(a.local),lift=str(a.lift),old_raw=raw_add,gauges=len(G),outputs=out,scope='Actual integer compact lift for all four blocks and exact full raw tensor replay. Finite gauge catalogue signed permutations only, records raw addition and projective residual factor contacts; neither rank reduction nor global arithmetic optimum claimed.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
