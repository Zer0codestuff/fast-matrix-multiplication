"""Standard-library direct replay against immutable D1069, no chart or prior R witness needed."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import gcd,lcm,prod
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors'];assert len(D)==48
const=(-1,-2,-1,-2,-1,-2)
def sign(p):
 e,L=p
 return Q(sum(v*(-1)**sum(g)for g,v in L), prod(q**n for q,n in zip(const,e)))
S=[[[sign(v)for v in a]for a in s]for s in D]
V=list(product(range(16),repeat=3))
def dense(A):
 # Directly flatten pairs in source order x,y,z.
 C=[[0]*16 for v in range(256)]
 for s in A:
  for v,(i,j) in enumerate(product(range(16),repeat=2)):
   a=s[0][i]*s[1][j]
   if a:
    C[v]=[x+a*y for x,y in zip(C[v],s[2])]
 return sum(C,[])
Y=dense(S[32:]);X=dense(S[:32])
assert len(Y)==len(X)==4096 and all(v.denominator==1 for v in Y)
D961=p.parent.parent/'astra-D'/'verify-D961-DPS48-universal-binary-residual.json'
raw0=D961.read_bytes()
assert sha256(raw0).hexdigest()=='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
Y0=[0]*4096
for j,v in json.loads(raw0)['full_integral_nonzero_residual']:Y0[j]=v
assert [v.numerator%2 for v in Y]==[v%2 for v in Y0]
assert Y!=Y0 and sum(v!=0 for v in Y)==3274
T=[int((u%4==v//4)and(v%4==w//4)and(w%4==u//4))for u,v,w in V]
assert [a+b for a,b in zip(X,Y)]==T
def integral(s):
 c=Q(1)
 I=[]
 for a in s:
  L=lcm(*(x.denominator for x in a))
  Z=[int(v*L)for v in a];g=gcd(*Z);assert g
  c*=Q(g,L);I.append([v//g for v in Z])
 if c.denominator!=1:return None
 I[2]=[v*c.numerator for v in I[2]]
 return I
def ic(s):return integral(s)is not None
E=[ic(s)for s in S[:32]]
I=[integral(s)for s in S[:32]]
assert all(E) and dense(I)==X
B0=(p/'verify_F442_actual_D1069_integer17.json').read_bytes()
N=[];Z=[];F=[]
for d in json.loads(B0):
 if 'integer_core_factors'not in d:continue
 A=d['integer_core_factors']
 assert len(A)==17 and all(len(s)==3 and all(len(a)==16 and any(a) and all(type(v)is int for v in a)for a in s)for s in A)
 assert dense(A)==Y
 # 3 exact native matrix leg ranks, cyclic cubic trace and binary activity.
 def rank(U):
  M=[[Q(v)for v in U[4*i:4*i+4]]for i in range(4)]
  r=0
  for j in range(4):
   h=next((k for k in range(r,4)if M[k][j]),None)
   if h is None:continue
   M[r],M[h]=M[h],M[r];a=M[r][j];M[r]=[v/a for v in M[r]]
   for k in range(r+1,4):
    a=M[k][j];M[k]=[v-a*w for v,w in zip(M[k],M[r])]
   r+=1
  return r
 def trace(s):
  return sum(s[0][4*i+j]*s[1][4*j+k]*s[2][4*k+i]for i,j,k in product(range(4),repeat=3))
 mm=[tuple(map(rank,s))for s in A];tx=[trace(s)for s in A]
 r2=[[[v%2 for v in a]for a in s]for s in A]
 assert all(all(any(a)for a in s)for s in r2)
 assert len({tuple(tuple(a)for a in s)for s in r2})==17
 print('u',d['u'],'all native coeff 4096 exact','leg-ranks',mm,'cyclic traces',tx,'max',d['max_coefficient'])
 Z.append(dict(u=d['u'],native_exact=4096,slot_ranks=mm,slot_traces=tx,max_coefficient=d['max_coefficient'],binary_distinct=len(r2)))
 N.append(A)
 A49=I+A
 assert len(A49)==49 and dense(A49)==T
 F.append(dict(parameter=d['u'],terms=A49,max_coefficient=max(abs(v)for s in A49 for a in s for v in a)))
assert len(N)==2
assert sorted([(tuple(a),tuple(b),tuple(c))for a,b,c in N[0]])!=sorted([(tuple(a),tuple(b),tuple(c))for a,b,c in N[1]])
print('integer original exteriors',sum(E),'nonintegral', [i for i,b in enumerate(E)if not b], 'core nonzero',sum(v!=0 for v in Y),'binary nonzero',sum(v.numerator%2 for v in Y))
for s in S[:32]:
 if not ic(s):
  print('nonintegral exterior whole slot',S.index(s),list(sorted(set(v.denominator for a in s for v in a)))[:10]);break
R=dict(original_D1069_sha256=sha256(raw).hexdigest(),integer17_tape_sha256=sha256(B0).hexdigest(),source_core_nonzero=sum(v!=0 for v in Y),binary_nonzero=sum(v.numerator%2 for v in Y),integer_original_exterior_whole_slots=sum(E),noninteger_original_exterior_slots=[i for i,b in enumerate(E)if not b],specializations=Z)
(p/'verify_F442_direct_pinned_core_integer17.json').write_text(json.dumps(R,indent=2)+'\n')

(p/'verify_F442_pinned_32_anchors_integer49.json').write_text(json.dumps(F,separators=(',',':'))+'\n')
