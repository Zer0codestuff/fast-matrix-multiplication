"""D1069 → split F2 Laurent border upper for the exact F421/D961 tensor."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
p=Path(__file__).parent
D=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=D.read_bytes()
assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
J=json.loads((p.parent/'f421-replay'/'residual16_binary_exact_projection.json').read_text())
DS=p.parent.parent/'astra-D'/'verify-D961-DPS48-universal-binary-residual.json'
raw=DS.read_bytes()
assert sha256(raw).hexdigest()=='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
DS=json.loads(raw)

def pm(x,y):
 z=0
 while x:
  u=x&-x;x^=u;z^=y<<(u.bit_length()-1)
 return z
def pp(x,n):
 z=1
 for _ in range(n):z=pm(z,x)
 return z
def prod(x):
 z=1
 for y in x:z=pm(z,y)
 return z
def pr(x):
 return (x&-x).bit_length()-1 if x else 10**8
def xor(o):
 a=0
 for u in o:a^=u
 return a
def coeffs(s,arg):
 def expr(v):
  e,L=v
  return xor(prod(pp(t,a)for t,a in zip(arg,g)) for g,c in L if c%2)
 # Uniform denominator in each leg (even on identically zero coefficient entries).
 C=[]
 for row in s:
  e=tuple(row[0][0])
  assert all(tuple(x[0])==e for x in row)
  C.append((e,tuple(expr(x)for x in row)))
 return C

def geometry(T):
 native={256*(4*i+j)+16*(4*j+k)+(4*k+i) for i,j,k in product(range(4),repeat=3)}
 V=[0]*4096;R=[0]*4096;V0=[0]*4096
 U=tuple(y for x in T for y in (x,x^1))
 C=[coeffs(s,T)for s in D]
 all_exp=[tuple(sum(s[a][0][i]for a in range(3))for i in range(6))for s in C]
 e_common=tuple(max(x[i]for x in all_exp)for i in range(6))
 den=prod(pp(u,j)for u,j in zip(U,e_common))
 val=pr(den)
 assert den and val<10**8
 d0=[sum(D[j][a][0][0][k]for a in range(3))for j in range(32)for k in (1,3,5)]
 assert d0==[0]*len(d0)
 degrees=[];atom_val=[]
 for j,s in enumerate(C):
  N=prod(pp(u,k-i)for u,k,i in zip(U,e_common,all_exp[j]))
  L=[[(k,v)for k,v in enumerate(x[1])if v]for x in s]
  degrees.append(tuple(len(x)for x in L))
  term_val=sum(min((pr(v)for _,v in X),default=10**8)for X in L)
  denom_val=pr(prod(pp(u,k)for u,k in zip(U,all_exp[j])))
  if all(L):atom_val.append(term_val-denom_val)
  else:atom_val.append(None)
  for (a,x),(b,y),(c,z) in product(*L):
   k=256*a+16*b+c
   q=prod([N,x,y,z])
   V[k]^=q
   if j>=32:R[k]^=q
   else:V0[k]^=((x&y&z)&1)
 assert set(k for k,z in enumerate(V)if z)==native
 assert all(z==den for z in V if z)
 assert all((z&((1<<val)-1))==0 for z in R)
 L=[(z>>val)&1 for z in R]
 assert all(z==((k in native)^V0[k])for k,z in enumerate(L))
 X={int(k):int(c)%2 for k,c in DS['full_integral_nonzero_residual']}
 # The two ambient gauges need not coincide, but their concise projections do.
 I=J['physical_coordinate_slices']
 P=[[sum(L[256*a+16*b+c]<<j for j,c in enumerate(I[2]))for b in I[1]]for a in I[0]]
 assert P==J['projected_tensor_row_bits']
 assert set(map(tuple,DS['binary_concise_support']))=={(i,j,k)for i,j,k in product(range(8),repeat=3)if P[i][j]>>k&1}
 return dict(t_polynomial_bits=T,denominator_degree=den.bit_length()-1,denominator_valuation=val,active_core_terms=sum(q is not None for q in atom_val[32:]),core_atom_valuations=atom_val[32:],
    max_exterior_pole=max(-q for q in atom_val[:32]if q is not None),full_limit_nnz=sum(L),full_D961_ambient_match=all(L[k]==X.get(k,0)for k in range(4096)),projection_nnz=sum(v.bit_count()for u in P for v in u))

standard=geometry((3,1,3))
G=[standard]
for a,b,c in product(range(1,4),range(0,4),range(1,4)):
 t=(1|(1<<a),1 if b==0 else 1|(1<<b),1|(1<<c))
 if t!=(3,1,3):G.append(geometry(t))
out=dict(standard=standard,number_of_paths=len(G),min_active=min(z['active_core_terms']for z in G),active_hist={str(n):sum(z['active_core_terms']==n for z in G) for n in sorted(set(z['active_core_terms']for z in G))},checks=G)
(p/'verify_F425_binary_Laurent_core.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items()if k!='checks'},indent=2))
