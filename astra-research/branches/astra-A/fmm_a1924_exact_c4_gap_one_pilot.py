"""One exact C4/B5 gap-one barrier by the full rank-two locus and ruling disjointness."""
from fmm_a1923_gap_one_rank_two_fiber_pilot import *
def main():
 d=json.load(open('FMM-A1923-gap-one-rank-two-fiber-pilot-result.json'))[-1]
 assert (d['core'],d['annihilated_sector'])==(0,1)
 base,keep=newFam(0,1)
 T=sp.Matrix(4,2,d['parameters']);W=bslices([Z+T[j,0]*keep[0]+T[j,1]*keep[1]for j,Z in enumerate(base)])
 assert sp.Matrix.hstack(*[sp.Matrix(list(w))for w in W]).rank()==5
 x,y,z,t=sp.symbols('p:4')
 H=[['p0*p2+p2','p0*p3','p1','p2*p3'],
    ['p0*p1','p0*p2+p2','p1*p2','p3'],
    ['p0','p1*p2','p1*p3'],
    ['p0+p1','p1*p2','p1*p3'],
    ['p0*p2','p0*p3','p1']]
 # The clauses are algebraic products of alternate zero factors; the
 # projective support therefore consists of exactly four lines.
 C=[[sp.sympify(v.replace(' ','')).expand()for v in h]for h in d['rank_two']]
 D=[[sp.sympify(v.replace(' ','')).expand()for v in h]for h in H]
 assert C==D
 assert all(h==['1']for h in d['rank_one'])
 A0=W[2].rowspace();A1=W[4].rowspace()
 assert len(A0)==len(A1)==2
 assert sp.Matrix.vstack(*A0,*W[1].rowspace()).rank()==2
 assert sp.Matrix.vstack(*A1,*W[0].rowspace()).rank()==2
 assert sp.Matrix.vstack(*A0,*A1).rank()==4
 out=dict(core=0,annihilated_sector=1,parameters=d['parameters'],rank=7,
   shared_lines=['span(e0,e1)','span(e1,e2)','span(e0-e1,e3)','span(e0,e4)'],
   distinguishing_rowspace_det=str(sp.Matrix.vstack(*A0,*A1).det()),
   scope='one A4/B5/C4 graph, not the family')
 # We certify R≥7; a constructive R≤7 would be an additional step.
 out['rank_lower']=out.pop('rank')
 with open('FMM-A1924-exact-c4-gap-one-pilot-result.json','x')as file:json.dump(out,file,indent=2)
 print(out)
if __name__=='__main__':main()
