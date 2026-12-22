"""Exact 2x2 determinant certificates for joint pole exits, independent of SAT/CNF."""
from fractions import Fraction as Q
import collections as co,itertools as it,json
from pathlib import Path
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1282_rankone_for_joint_pole_exit import endpoint
def proj(D,a,b,c,d):
    return [sum(x*D.get(36*i+y,0)for i,x in A.items())for A in (a,b)for y in (c,d)]
def test(D,X,RHS,a,b,c,d):
    R=[proj(V,a,b,c,d)for V in D]
    K=proj(X,a,b,c,d)
    return (all(not (v[0]or v[2]or v[3])for v in R) and not K[2] and K[0]*K[3]!=0),K
def unit_candidates(D,X):
    # elementary 2x2 projections with two signed coordinate differences or single coordinates.
    R=co.defaultdict(dict)
    for i,V in enumerate(D):
        for k,v in V.items():R[k//36,k%36][i]=v
    G={}
    for c in range(36):
        L=[]
        for i in range(36):
            if not R[i,c]:L.append({i:Q(1)})
        for i,j in it.combinations(range(36),2):
            A,B=R[i,c],R[j,c]
            if A and B and A.keys()==B.keys():
                k=next(iter(A));r=A[k]/B[k]
                if all(A[k]==r*B[k]for k in A):L.append({i:Q(1),j:-r})
            elif not A and not B:L.append({i:Q(1),j:Q(-1)})
        G[c]=L
    def annih(A,c):
        Z={}
        for i,v in A.items():
            for j,w in R[i,c].items():Z[j]=Z.get(j,0)+v*w
        return not any(Z.values())
    def evaluate(A,c):return sum(x*X.get(36*i+c,0)for i,x in A.items())
    for c,L in G.items():
        C=[A for A in L if evaluate(A,c)]
        if not C:continue
        for B in L:
            if evaluate(B,c):continue
            for d in range(36):
                if d!=c and evaluate(B,d)and annih(B,d):
                    return C[0],B,c,d
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1280-joint-singular-endpoint-target-rank-result.json').read_text())
    out=[]
    for G in R:
        if not G['candidates']:continue
        h,g=G['h'],G['g'];U=dirs(S,K,h,g)
        for i,E in enumerate(G['candidates']):
            if E['exact_saved']<1:continue
            D,X,T,RHS=endpoint(S,U,E)
            a,b,c,d={26:Q(1),27:Q(-1)},{32:Q(1),33:Q(-1)},34,35
            valid,V=test(D,X,RHS,a,b,c,d)
            if not valid:
                C=unit_candidates(D,X)
                if C:
                    a,b,c,d=C;valid,V=test(D,X,RHS,a,b,c,d)
            Z=dict(case=i,valid=valid)
            if valid:
                Z.update(row_a=[[i,str(v)]for i,v in a.items()],row_b=[[i,str(v)]for i,v in b.items()],
                        cols=[c,d],missing=[str(v)for v in V],determinant=str(V[0]*V[3]),
                        rhs_nonzero=[j for j,R in enumerate(RHS)if proj(R,a,b,c,d)[0]])
                assert Z['rhs_nonzero']
            print(Z,flush=True);out.append(Z)
    with Path('FMM-A1285-joint-pole-rank-two-projection-result.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
if __name__=='__main__':main()
