"""Finite within-rank gauge descent for the repeated Orly 2×6×8 stock leaf."""
import sys
import F258_stock_arithmetic_exact_beam as M
from F206_rational_pencil_arithmetic_optimizer import arith,cse
from F211_verify_stochastic_signed_cse import trans
def cost(U):
 a,b=cse(U);dc=len({i for R in U for i,w in R if abs(w)==2})
 return a+dc,b-dc
def score(T):
  A,B,C=zip(*T,strict=True);ad,s,O=arith(A,B,C)
  D=[len(A[0]),len(B[0]),len(A)];c=[]
  for U,n in zip(O,D,strict=True):
     x=cost(U);y=cost(trans(U,n));z=(y[0]+n-len(U),y[1])
     c.append(min([x,z],key=lambda q:(sum(q),q[1],q[0])))
  return (sum(a for a,b in c),sum(b for a,b in c)),ad,s
if __name__=='__main__':
  M.scores=score
  M.run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
