"""Exploit the number of terms outside the forced Segre quadric."""
from pathlib import Path
import collections as co,itertools as it,json
import sympy as sp
from fmm_a1823_affine_near_block_koszul_robustness import rr
def ker(A,n):
 U=A.nullspace()
 return sp.Matrix.hstack(*U)if U else sp.zeros(n,0)
def get(M):
 return sp.Matrix(M).applyfunc(sp.Rational)
def main():
 R=[]
 for P in json.loads(Path('FMM-A1835-exceptional-near-four-way-flattening-result.json').read_text()):
    A,B,C,D=map(get,P['new']);n,m=A.shape
    L=B.row_join(C);M=B.col_join(C)
    LA=ker(L.T,n).T;LB=ker(M,m)
    assert LA.rows==2 and LB.cols==1
    F0=LA*A;F1=LA*D;G0=A*LB;G1=D*LB
    rank_B=rr(F0.col_join(F1));rank_A=rr(G0.row_join(G1))
    J0=F0.col_join(F1);Bf=sp.Matrix.hstack(*J0.T.columnspace())
    checks=[]
    for p,q in ((B,C),(C,B)):
       F=A.row_join(p).col_join(q.row_join(D));rank=rr(F)
       U=ker(F.T,2*n).T;W=ker(F,2*m).T
       checks.append(dict(rank=rank,allowed_a=U[:,:n].col_join(U[:,n:]),allowed_b=W[:,:m].col_join(W[:,m:])))
    QA=checks[0]['allowed_a'].col_join(checks[1]['allowed_a'])
    QB=checks[0]['allowed_b'].col_join(checks[1]['allowed_b'])
    print(P['E'],'s4 projected A/B ranks',rank_A,rank_B,'B span outside',rr(J0*LB),'s2 ranks',[(p['rank'],n-rr(p['allowed_a']),m-rr(p['allowed_b']))for p in checks],'s2 both',n-rr(QA),m-rr(QB),flush=True)
    R.append(dict(E=P['E'],s4=dict(rank_A=rank_A,rank_B=rank_B,B_span_outside=rr(J0*LB)),s2=dict(allowed_a=n-rr(QA),allowed_b=m-rr(QB))))
 with Path('FMM-A1839-four-way-diagonal-off-count-saturation-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
