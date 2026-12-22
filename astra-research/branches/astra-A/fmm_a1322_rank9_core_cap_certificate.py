"""Verify the explicit slice matrix and field-universal cap of rank-two images."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as s
def main():
    H=next(F for F in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if F['index']==52)
    assert H['indices']==[30,31,32,39,40,41,126,127,150] and H['shape']==[7,6,6]
    z=s.symbols('x:7');x0,x1,x2,x3,x4,x5,x6=z
    M=s.zeros(6)
    for (i,j,k),v in H['compact_tensor']:M[j,k]+=s.Rational(v)*z[i]
    T=s.Matrix([[x0,-x0-x1,x4,0,0,0],[x1,0,x2+x3,0,0,0],[0,0,x3,x2,x1,-x5],
        [0,0,0,x4,x0,x5],[0,0,0,x4,x4,x5],[-x6,x6,0,0,x6,0]])
    assert M==T
    # Unit minor for 7-dimensional slice space, uniform in every field.
    basis=[(0,0),(1,0),(2,3),(2,2),(0,2),(3,5),(5,4)]
    D=s.Matrix([[M[i,j].coeff(x)for x in z]for i,j in basis]);assert abs(D.det())==1
    V=[(1,0,0),(1,-1,0),(1,0,1),(1,-1,1)]
    C=[int(s.Matrix(R).det())for R in it.combinations(V,3)]
    assert all(abs(n)==1 for n in C)
    # Verify both nonzero-quotient branches give a visible rank-two minor.
    assert M[3,:]-M[4,:]==s.Matrix([[0,0,0,0,x0-x4,0]])
    assert M.extract([0,3],[0,3]).det()==x0*x4
    # Independent exhaustive tiny compatible-field checks of the rank-two image implication.
    Hst=[]
    for p in (2,3,5):
        c=0;b=0
        for v in it.product(range(p),repeat=7):
            a,x,y,w,z,t,u=v
            if (a,x,z)==(0,0,0):continue
            R=[[a,-a-x,z,0,0,0],[x,0,y+w,0,0,0],[0,0,w,y,x,-t],
               [0,0,0,z,a,t],[0,0,0,z,z,t],[-u,u,0,0,u,0]]
            B={}
            for Q0 in R:
                W={i:c%p for i,c in enumerate(Q0)if c%p}
                while W:
                    j=min(W);v0=W[j]
                    if j not in B:
                        d=pow(v0,-1,p);B[j]={i:x*d%p for i,x in W.items()};break
                    for i,x0 in B[j].items():
                        w0=(W.get(i,0)-v0*x0)%p
                        if w0:W[i]=w0
                        else:W.pop(i,None)
                if len(B)>2:break
            if len(B)<=2:
                c+=1;assert len(B)==2 and a
                U=(1,x*pow(a,-1,p)%p,z*pow(a,-1,p)%p)
                assert U in [tuple(t%p for t in V0)for V0 in V]
            b+=1
        Hst.append(dict(p=p,outside_coefficients=b,rank2_nonzero_images=c))
    print('unit slice minor',D.det(),'cap determinants',C,'finite checks',Hst,flush=True)
    with Path('FMM-A1322-rank9-core-cap-certificate.json').open('x')as file:json.dump(dict(support=H['indices'],slice_matrix=str(M),slice_minor=int(D.det()),cap_determinants=C,finite_checks=Hst),file,indent=2);file.write('\n')
if __name__=='__main__':main()
