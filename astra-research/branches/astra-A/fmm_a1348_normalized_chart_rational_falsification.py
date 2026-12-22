"""Find possible low-rank directions at half-integer coordinates; exact verification."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1240_pole_packet_ranks import rank_dense
from fmm_a1237_portal_native_shears import P
def main():
 H=json.loads(Path('FMM-A1345-normalized-chart-stabilizer-elimination-result.json').read_text());F=[]
 for row in H:
    if row['pivots']>=46:continue
    x=sp.symbols(' '.join(row['x']));m,n=row['size']
    programs=[sp.Poly(z,*x)for i,j,z in row['residual']]
    loc=[(i,j)for i,j,v in row['residual']];N=[]
    for z in programs:
        N.append([(exp,int(v.p)*pow(int(v.q),-1,P)%P)for exp,v in z.terms()])
    R=co.Counter();Z=[];Q=[]
    for z in it.product([0,1,-1,sp.Rational(1,2),sp.Rational(-1,2)],repeat=len(x)):
        y=[int(sp.Rational(v).p)*pow(int(sp.Rational(v).q),-1,P)%P for v in z]
        V=[sum(a*sp.prod(pow(p,e,P)for p,e in zip(y,exp))for exp,a in one)%P for one in N]
        M=[[0]*n for _ in range(m)]
        for (i,j),v in zip(loc,V):M[i][j]=v
        r=rank_dense(M)+row['pivots'];R[r]+=1
        if r<=45:
            M=sp.zeros(m,n)
            for (i,j),v in zip(loc,programs):M[i,j]=v.eval(dict(zip(x,z)))
            rr=M.rank()+row['pivots'];Z.append([z,rr,r])
            if rr<=45:Q.append([z,rr,r])
    F.append(dict(h=row['h'],ab=row['ab'],counts=R,exceptions=Z,witness=Q))
    print(row['h'],row['ab'],dict(R),'exception',Q[:20],flush=True)
 with Path('FMM-A1348-normalized-chart-rational-falsification-result.json').open('x')as file:json.dump(F,file,default=str)
if __name__=='__main__':main()
