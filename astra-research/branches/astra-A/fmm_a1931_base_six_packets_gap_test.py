"""Exact native six-packet sample taking the C-gap test seriously."""
from fmm_a1899_five_packet_exceptional_lift import *
def main():
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 cases=[]
 for k in range(1):
  A=[k,(k+1)%3,(k+2)%3];g=H[k]+H[k+3]
  for J in it.combinations(g,6):
   d=[len(span(S[i][j]for i in J))for j in A]
   if any(x>y for x,y in zip(d,[5,5,4])):continue
   P=[span(S[i][j]for i in J)for j in A]
   T=tensor([[coordinate_target(Z,S[i][j])for j,Z in zip(A,P)]for i in J])
   M=[sp.Matrix(d[0],d[1],lambda i,j:sp.Rational(T.get((i,j,k0),0)))for k0 in range(d[2])]
   rank,G=r1span(M)
   O=dict(slot=J,shape=d,native_Cspan_upper=rank)
   cases.append(O)
   print(O,flush=True)
 with open('FMM-A1931-base-six-packets-gap-test-result.json','x')as file:json.dump(cases,file,indent=2)
if __name__=='__main__':main()
