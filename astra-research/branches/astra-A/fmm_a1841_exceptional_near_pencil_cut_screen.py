"""Look for a 4+5 decomposition into two pencils before nonlinear search."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1823_affine_near_block_koszul_robustness import rr
def get(W):return sp.Matrix(W).applyfunc(sp.Rational)
def main():
 R=[]
 for T in json.loads(Path('FMM-A1835-exceptional-near-four-way-flattening-result.json').read_text()):
    K=list(map(get,T['new']));C={}
    for ax in range(2):
       D=[]
       for a,b in [(0,1),(1,0),(1,1),(1,-1),(1,2),(2,1),(0,-1),(1,sp.Rational(1,2))]:
          X,Y=(a*K[0]+b*K[2],a*K[1]+b*K[3])if ax==0 else (a*K[0]+b*K[1],a*K[2]+b*K[3])
          d=[rr(X.row_join(Y)),rr(X.col_join(Y)),max(rr(X+t*Y)for t in (-2,-1,0,1,2))]
          D.append([[str(a),str(b)],d,max(d)])
       C[ax]=D
    W={}
    for x in it.product(range(-2,3),repeat=4):
       if next((a for a in x if a),0)!=1:continue
       F=sum((a*B for a,B in zip(x,K)),sp.zeros(*K[0].shape));W[x]=(rr(F),F)
    low=sorted(W,key=lambda k:W[k][0]);M=[]
    for i,x in enumerate(low):
       for y in low[i+1:]:
          if sp.Matrix([x,y]).rank()<2:continue
          X,Y=W[x][1],W[y][1]
          al=max(rr(X.row_join(Y)),rr(X.col_join(Y)))
          if al>5:continue
          O=tuple(tuple(r)for r in sp.Matrix([x,y]).rref()[0].tolist())
          M.append((al,O))
       if i>=27:break
    print(T['E'],'ruling cuts',C,'low planes',len({q[1]for q in M}), 'min',min((q[0]for q in M),default=None),flush=True)
    R.append(dict(E=T['E'],rulings=C,low_planes=[[v,[[str(x)for x in r]for r in q]]for v,q in sorted(set(M),key=str)]))
 with Path('FMM-A1841-exceptional-near-pencil-cut-screen-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
