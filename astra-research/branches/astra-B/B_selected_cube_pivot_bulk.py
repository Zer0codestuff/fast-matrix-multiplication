"""Expand the pure selected-triangle bulk after the two cube pivots, exactly."""
from collections import defaultdict, Counter
from itertools import product
from pathlib import Path
import json
from scout_E37_pair_patch_arc_gauge import arcs
from E41_two_leg_arithmetic import arcs_B
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'

def rawC(tag):
    k,V,b=tag
    if k=='tri':V=V[1:]+V[:1]
    return [(c,x,y,w*(-1 if b else 1)) for c,x,y,w in arcs((k,V,b))]

def add_arcs(D,X):
    for k,i,j,c in X:D[i,j,k]+=c

def abstract():
    U=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text())[0]
    V=tuple(U['orientation']);rot={e:i for i,e in enumerate(zip(V,V[1:]+V[:1]))}
    X=defaultdict(int);source=[]
    for (k,F,b),q in U['terms']:
        if k!='tri':continue
        assert q==1;t=(k,tuple(F),b);A=Counter();B=Counter();C=Counter()
        for p in (t,('cube',V,1)):add_arcs(A,arcs(p))
        for p in (t,('cube',V,0)):add_arcs(B,arcs_B(p))
        add_arcs(C,rawC(t))
        AA={};BA=defaultdict(int);CA=defaultdict(int)
        for (i,j),h in rot.items():
            c0=A[i,j,0]-A[i,j,1];c2=A[i,j,2]-A[i,j,3];assert c0==c2
            if c0:AA[(h,0)]=c0
            # B0 = -u_i-v_j; B3 = -x_i-y_j; B2 = f_ij-B0; B1 = g_ij-B3.
            BA['edge',h,0]+=B[i,j,2];BA['edge',h,1]+=B[i,j,1]
            for k1,k2,I,j0 in ((0,2,i,0),(0,2,j,1),(3,1,i,2),(3,1,j,3)):
                BA['point',I,j0]+=B[i,j,k2]-B[i,j,k1]
            for a in range(2):CA[h,a]+=C[i,j,2*a]-C[i,j,2*a+1]
        for (i,a),(s,j,b),(k,c) in product(AA,BA,CA):X[i,a,s,j,b,k,c]+=AA[i,a]*BA[s,j,b]*CA[k,c]
        source.append([t,list(AA.items()),[[K,w] for K,w in BA.items()if w],[[K,w] for K,w in CA.items()if w]])
    return {t:w for t,w in X.items() if w},source

def run():
    X,S=abstract();tab={k:[[0,0],[0,0]] for k in ('cyclic','reverse')};other=[]
    for (i,a,s,j,b,k,c),u in X.items():
        if s=='edge' and len({i,j,k})==3:
            typ='cyclic' if (j-i)%3==1 else 'reverse';tab[typ][b][c]+=u
        else:other.append([i,a,s,j,b,k,c,u])
    assert all(x%3==0 for M in tab.values() for Q in M for x in Q);tab={k:[[x//3 for x in Q] for Q in M] for k,M in tab.items()}
    R=rebate(X);assert all(x%3==0 for x in R.values());R={k:v//3 for k,v in R.items()};matrix=rebate_matrix(R)
    fields=dict(derived_core=tab,rebate_matrices=matrix,rebate_rank_per_directed_arc=sum(U['rank'] for U in matrix),rebate_monomials=[[*t,v] for t,v in sorted(R.items())],other_terms_after_orientation=other,raw_tensor_monomials=len(X),remaining_correction_monomials=len(other),source=S)
    (HERE/'B-SELECTED-CUBE-PIVOT-BULK.json').write_text(json.dumps(fields,indent=2)+'\n');print({k:v for k,v in fields.items() if k not in ('source','other_terms_after_orientation','rebate_monomials','rebate_matrices')},flush=True)

def rebate(X):
    """Gather all non-core monomials as three small B/C matrices per fixed arc."""
    R=Counter()
    for (i,a,s,j,b,k,c),u in X.items():
        if s=='edge' and len({i,j,k})==3:continue
        if s=='edge':
            v=j if i!=j and j==k else i
            a0=(i-v)%3;b0=(j-v)%3;c0=(k-v)%3;ss=int(a0!=0)+int(b0!=0)+int(c0!=0)
        else:
            v=k if i!=k and (j-i)%3==2 else i
            a0=(i-v)%3;b0=(j-v)%3;c0=(k-v)%3;ss=int(a0!=0)+int(b0==2)+int(c0!=0)
        assert ss<=1,('not uniquely aggregatable',(i,a,s,j,b,k,c),v,ss)
        R[a0,s,b0,b,c0,c,1-ss]+=u
    return {t:w for t,w in R.items() if w}

def rebate_matrix(R):
    import sympy as sp
    m=sp.symbols('m');A=[]
    for a0 in range(3):
        D={(s,j,b,k,c):v0+v1*(m-2) for (a,s,j,b,k,c,z),w in R.items() if a==a0 for v0,v1 in [[R.get((a,s,j,b,k,c,0),0),R.get((a,s,j,b,k,c,1),0)]]}
        E0=sorted({(s,j,b) for s,j,b,k,c in D.keys()});E1=sorted({(k,c) for s,j,b,k,c in D.keys()});M=sp.Matrix([[D.get((*b0,*c0),0) for c0 in E1] for b0 in E0]);L,U=M.rank_decomposition();assert L*U==M
        A.append(dict(A=a0,B=E0,C=E1,rank=L.cols,matrix=[[str(v) for v in x] for x in M.tolist()],left=[[str(v) for v in x]for x in L.tolist()],right=[[str(v) for v in x]for x in U.tolist()]));print('rebate',a0,M.shape,L.cols,flush=True)
    return A

if __name__=='__main__':run()
