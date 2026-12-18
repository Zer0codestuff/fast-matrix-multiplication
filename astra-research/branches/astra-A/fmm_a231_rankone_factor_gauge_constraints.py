"""Independent ternary envelopes for all physical axes from rank-one coefficient matrices."""
from fmm_a230_complete_two_axis_ternary_gauge import *

def factor(M):
 c=np.argmax(np.any(M!=0,axis=0));v=M[:,c].astype(np.int64);g=math.gcd(*(int(x) for x in v));
 if not g:return None
 if next(v[v!=0].flat)<0:g=-g
 v=v//g;l=int(np.flatnonzero(v)[0]);q=int(v[l]);w=M[l,:].astype(np.int64)
 if np.any(w%q):return None
 w=w//q
 return (v,w) if np.array_equal(np.outer(v,w),M) else None

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();n,T=data0(a.seed);A=[];R=[];S=[];C=[]
 for W in T:
  A.append([f for (Z) in W if (f:=factor(Z)) is not None])
 for k in range(3):
    D=np.array([v for v,w in A[k]],dtype=np.int64);E=np.array([w for v,w in A[(k+2)%3]],dtype=np.int64)
    q0=fmpz_mat(D.tolist()).rank();q1=fmpz_mat(E.tolist()).rank();z=dict(axis=k,dim=n[k],left_constraint_rank=q0,right_constraint_rank=q1,left_rows=len(D),right_rows=len(E));
    if q0==n[k] and q1==n[k]:
        W,H,_,_=feasible(D);V,I,_,_=feasible(E);z.update(candidate_rows=len(W),candidate_cols=len(V),left_bases=math.comb(len(W),n[k]),right_bases=math.comb(len(V),n[k]),
          R=W.tolist(),S=V.tolist(),raw_left=D.tolist(),raw_right=E.tolist())
    print({k:v if not isinstance(v,list) else len(v) for k,v in z.items()},flush=True);C.append(z)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),results=C,scope='Every rank-one coefficient matrix remains rank one under global unimodular basis changes. Ternarity of its integer matrix then forces both primitive factor vectors to be ternary. Per-axis complete finite candidate envelopes when these constraints span.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
