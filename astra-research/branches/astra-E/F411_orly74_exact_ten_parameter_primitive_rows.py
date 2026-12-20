"""Four affine A directions + three independent exact affine C directions."""
from itertools import product
from collections import Counter
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F384_orly74_pure_C_shift_transport_scout import purec
from F386_orly74_exact_five_parameter_schur_proof import mul
from F411_sparse_poly_primitive_row_solve import bareiss
from F175_r45_independent_receiver_atlas import p
import time,sys,json,gzip
def run(which):
 t0=time.perf_counter();J=json.loads((p/'F407-ORLY74-FIXED-C-AFFINE-CARRIER-KRYLOV.json').read_text())
 K=next(u for u in J['carriers']if u['index']==which)
 tag=list(range(K['dimension']));direction_data=K['directions']
 src='2x6x8_m74_Q_F135-Orly.txt.gz';q,T=get(src);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
 Zc=purec('F365-ORLY74-FIXED-C-NONLINEAR-RATIONAL-ARCS-k30-p2305843009213693951.json',C);S=[[g for g,V in enumerate(U)if any(V)]for U in Zc];assert len(set(sum(S,[])))==16
 M=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(len(tag))));Z=M.constant(0);one=M.constant(1);vs=M.gens();origin=(0,)*len(tag)
 V0=[[[fmpq(w)for w in V]for V in U]for U in K['directions']]
 assert fmpq_mat([[w for V in U for w in V]for U in V0]).rank()==len(tag)
 U=[[M.constant(w)+sum((V[g][i]*x for V,x in zip(V0,vs,strict=True)if V[g][i]),Z)for i,w in enumerate(A[g])]for g in range(n)]
 changed=[g for g,V in enumerate(U)if any(w.total_degree()>0 for w in V)]
 print('nonconstant A columns',len(changed),flush=True)
 def dyad(H,K):return [[u[i]*v[j]for u,v in zip(H,K,strict=True)]for i,j in product(range(a),range(c))]
 P=dyad(U,C);Q=[dyad([U[g]for g in L],[H[g]for g in L])for H,L in zip(Zc,S,strict=True)]
 P0=fmpq_mat([[w(*origin)for w in V]for V in P]);I=ys(P0.transpose());P0I=rows(P0,I).inv();goal=P0*fmpq_mat(B)
 W0=[ [P0I[i,j]for j in range(n)]for i in range(n)]
 L=mul(W0,[P[i]for i in I],Z);LQ=[mul(W0,[R[i]for i in I],Z)for R in Q]
 W=[sum((R[i]for R in LQ),[])+[M.constant(w)for w in B[i]]for i in range(n)]
 Cmat=[[L[i][j]for j in changed]for i in changed];Rhs=[W[i]for i in changed]
 T0,Delta=bareiss(Cmat,Rhs,M,'solve P')
 print('first symbolic solve degree',Delta.total_degree(),'terms',len(Delta.to_dict()),'seconds',time.perf_counter()-t0,flush=True)
 NX=[];im={g:i for i,g in enumerate(changed)}
 for i in range(n):
    if i in im:NX.append(T0[im[i]])
    else:NX.append([v*Delta-sum((L[i][g]*T0[j][k]for j,g in enumerate(changed)if L[i][g] and T0[j][k]),Z)for k,v in enumerate(W[i])])
 G=Delta
 for R in NX:
    for w in R:
       if w:G=G.gcd(w)
       if G.total_degree()==0:break
    if G.total_degree()==0:break
 NX=[[w//G for w in V]for V in NX];Delta=Delta//G
 PW=mul(P,NX,Z)
 assert all([v*Delta for v in U]==V[-b:]for U,V in zip(goal.tolist(),PW,strict=True))
 assert [PW[i][:-b]for i in I]==[[v*Delta for v in sum((R[i]for R in Q),[])]for i in I]
 print('full A-only tensor witness + all pivot coefficient rows verified; reduced denominator degree',Delta.total_degree(),len(Delta.to_dict()),time.perf_counter()-t0,flush=True)
 E=[];Eker=[];ranks=[];offset=0
 for j,Q0 in enumerate(Q):
    l=len(Q0[0]);T=[[q*Delta-v for q,v in zip(Q1,P0[offset:offset+l],strict=True)]for Q1,P0 in zip(Q0,PW,strict=True)]
    for i,X in enumerate(T):
       nonzero=[w for w in X if w]
       if not nonzero:continue
       G=nonzero[0]
       for w in nonzero[1:]:
          G=G.gcd(w)
          if G.total_degree()==0:break
       T[i]=[w//G for w in X]
    O=fmpq_mat([[w(*origin)for w in X]for X in T])
    I0=ys(O);J0=ys(cols(O,I0).transpose());r=len(I0);ranks.append(r)
    W0=[k for k in range(l)if k not in set(I0)]
    Piv=[[T[i][j]for j in I0]for i in J0];Rhs=[[-T[i][j]for j in W0]for i in J0]
    A0,d0=bareiss(Piv,Rhs,M);K0=[[Z for u in W0]for k in range(l)]
    for k,L in zip(I0,A0,strict=True):K0[k]=L
    for i,k in enumerate(W0):K0[k][i]=d0
    assert not any(w for t in mul(T,K0,Z)for w in t)
    assert not any(w for t in mul(T,[NX[g][-b:]for g in S[j]],Z)for w in t)
    E.append(T);Eker.append(K0);offset+=l
 assert ranks==[1,1,3],ranks
 for j,L in enumerate(S):
    start=0
    for i,K in enumerate(S):
       W=[[NX[g][k]for k in range(start,start+len(K))]for g in L];start+=len(K)
       Y=mul(mul(E[j],W,Z),Eker[i],Z)
       assert not any(w for t in Y for w in t),('Krylov containment fails',j,i)
       print('exact invariant block',j,i,time.perf_counter()-t0,flush=True)
 def dump(w):return [[*map(int,I),str(v)]for I,v in sorted(w.to_dict().items())]
 # Keep the exact compositional witness compact: the 74 pivot rows and
 # seven A pencils uniquely determine W and base B by the checked solve.
 # Storing all repeated multiplied numerators would use large memory.
 import hashlib
 sha=hashlib.sha256()
 dense=0;support=Counter()
 for i,U in enumerate(NX):
   for j,w in enumerate(U):
      # Exact sparse polynomial lexicographic digest, streamed one entry.
      q=sorted(w.to_dict().items());dense+=len(q);support[len(q)]+=1
      sha.update((str(i)+','+str(j)+':'+repr([(tuple(map(int,e)),str(v))for e,v in q])+'\n').encode())
 out=dict(source=src,A_linear_carrier=which,A_directions=direction_data,changed_A_cols=changed,known_pivots=I,C_shift_slots=S,C_shift_entries=[[[i,str(w)]for i,w in enumerate(U[g])if w]for U,K in zip(Zc,S,strict=True)for g in K],
     denominator=dump(Delta),W_and_B0_exact_sparse_digest=sha.hexdigest(),W_and_B0_coefficient_entries=dense,W_and_B0_support_hist=dict(support),E_kernels=[[[dump(w)for w in U]for U in F]for F in Eker],normal_ranks=ranks,
     exact_base_replay=True,exact_inverse_replay=True,exact_nine_blocks=True,dimension=len(tag)+3,
     scope='Full rank-74 Q(x0..,z1,z2,z3) tensor identity with distinct independent A-direction linear controls and three disjoint affine C controls. Pivot rows specify unique W/B rational solve; each symbolic coefficient and all invariant blocks are replayed by this script. No rank drop or full smoothness asserted.')
 out['seconds']=time.perf_counter()-t0
 name=p/f'F411-ORLY74-EXACT-{len(tag)+3}-PARAMETER-CHART-carrier{which}.json.gz'
 stage=name.with_suffix('.gz.partial')
 with gzip.open(stage,'wt')as g:json.dump(out,g,separators=(',',':'))
 stage.replace(name)
 print({k:v if k not in ('W_and_B0_numerators','E_kernels','denominator','A_directions')else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
