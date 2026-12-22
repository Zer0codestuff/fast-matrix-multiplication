"""Linear obstruction for affine residues from three forced zero-corner signatures."""
from fmm_a1908_hook_rank_seven_symbolic import *
def case(W,u,c):
  F,Q,S,P=hook(W,u,c);assert F.rank()==6
  K=[canonmat(v).applyfunc(sp.factor)for v in F.nullspace()]
  T=sp.Matrix.hstack(*K); V=sp.Matrix.hstack(*T.columnspace())
  if V.cols!=3:return dict(state='not-three',dim=V.cols)
  u=sp.Matrix(list(u)).T;c=sp.Matrix(c)
  basis=[mx(P,v)for v in V.columnspace()]
  cols=sp.Matrix.hstack(*[B*c for B in basis]);rows=sp.Matrix.vstack(*[u*B for B in basis]).T
  if any((u*cols).applyfunc(sp.factor)):return dict(state='nonzero-corner')
  r=rows.nullspace();s=cols.nullspace()
  if sorted([len(r),len(s)])!=[1,2]:return dict(state='unbalanced-zero-corners',dimensions=[len(r),len(s)])
  br=next(sp.eye(6)[:,i]/u[i]for i in range(6)if u[i])
  cr=next(sp.eye(4)[i,:]/c[i]for i in range(4)if c[i])
  rb=[mx(basis,z) for z in r];sb=[mx(basis,z) for z in s]
  rd=[A-(A*c)*cr for A in rb];sd=[A-br*(u*A)for A in sb]
  rl=[(A*c)*rr.T for A in rb for rr in c.T.nullspace()]
  sl=[bb*(u*A)for A in sb for bb in u.nullspace()]
  rv=lambda T:sp.Matrix(list(T))
  BA=sp.Matrix.hstack(S,*[rv(A)for A in rl]);CA=sp.Matrix.hstack(S,*[rv(A)for A in sl])
  RB=sp.Matrix.hstack(*map(rv,rd));CB=sp.Matrix.hstack(*map(rv,sd))
  RB0=annih(BA)*RB;CB0=annih(CA)*CB
  if RB0.rank()>=2 or CB0.rank()>=2:return dict(state='same-side-linear-obstruction',r=RB0.rank(),s=CB0.rank())
  # One of the groups is a projective line in signature space; required to use
  # it twice, so it contributes a nonzero residue iff its linear quotient is nonzero.
  BA1=BA.row_join(RB);CA1=CA.row_join(CB)
  rsep=(annih(BA1)*CB).applyfunc(sp.factor)
  ssep=(annih(CA1)*RB).applyfunc(sp.factor)
  if RB0.rank()>0 and CB0.rank()>0 and (any(rsep) and not any((annih(BA1)*CA).applyfunc(sp.factor)) or any(ssep) and not any((annih(CA1)*BA).applyfunc(sp.factor))):
   return dict(state='between-sides-linear-obstruction',r=RB0.rank(),s=CB0.rank())
  H1=sp.Matrix.vstack(annih(BA1),annih(CA1));H=H1.nullspace()
  if not H:return dict(state='no-line')
  H=sp.Matrix.hstack(*H)
  if BA.row_join(H).rank()==BA.rank() or CA.row_join(H).rank()==CA.rank():return dict(state='common-line-parallel',dim=H.cols)
  X=next(x for x in sp.eye(4).columnspace()if V.row_join(x).rank()==4)
  h=sp.symbols('p:3')
  eta=V*sp.Matrix(h)+X
  L=annih(H)
  B0=sp.Matrix([eta[i]*eta[j]for i in range(4)for j in range(i,4)])
  N=annih(S)
  # Use a lift-independent ambient quadratic to keep H in the same coordinates.
  Z=mx(P,eta)
  quad=L*rv((u*Z*c)[0]*Z-(Z*c)*(u*Z))
  GG=sp.groebner(list(quad), *h)
  return dict(state='need-two-independent-lifts' if list(GG)!=[1] else 'no-fourth',r=RB0.rank(),s=CB0.rank(),Hdim=H.cols-4,ideal=list(map(str,GG)),freedoms=(len(rl),BA.rank()-4,len(sl),CA.rank()-4))
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));R=[]
 for (j,c,H),d in zip(iter_cases(),D):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   if d0['generic_rank'] !=6:continue
   U=UV[0]+t*UV[1];ret=case(W,U,c)
   print(c,h,'generic',ret,flush=True)
   R.append(dict(c=c,line=h,out=ret))
 with open('FMM-A1910-hook-rank-six-joined-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
