"""Independent exact replay for the nineteen-slot physical core and small static cores."""
from pathlib import Path
import itertools as it,json
import sympy as sp

def cp(S):
    T={}
    for A in S:
        A=[{i:sp.Rational(z)for i,z in W}for W in A]
        for t in it.product(*(B.keys()for B in A)):
            T[t]=T.get(t,0)+sp.prod(A[h][t[h]]for h in range(3))
    return {t:z for t,z in T.items()if z}
def tensor(U):return {tuple(t):sp.Rational(z)for t,z in U}
def main():
 H=next(Z for Z in json.loads(Path('FMM-A1431-physical-thirteen-packet-cores-result.json').read_text())if Z['packet_count']==11)
 X=tensor(H['tensor'])
 assert len(H['stock'])==19 and cp(H['stock'])==cp(H['seed'])==X
 for R in H['peels']:
    B=[{int(i):sp.Rational(v)for i,v in R['factors'][str(h)].items()}for h in range(3)]
    Y=dict(X)
    for t in it.product(*(W.keys()for W in B)):
        z=Y.get(t,0)-sp.prod(B[h][t[h]]for h in range(3))
        if z:Y[t]=z
        else:Y.pop(t,None)
    assert len({h for h,u in R['rows']})==2
    for h,u in R['rows']:
        a={int(i):sp.Rational(z)for i,z in u.items()}
        assert sum(z*a.get(i,0)for i,z in B[h].items())
        D={}
        for t,z in Y.items():
            w=(*t[:h],*t[h+1:]);D[w]=D.get(w,0)+z*a.get(t[h],0)
        assert not any(D.values())
    P=[{j:k for k,j in enumerate(W)}for W in R['indices']]
    X={tuple(P[h][t[h]]for h in range(3)):z for t,z in Y.items()if all(t[h]in P[h]for h in range(3))}
 assert X==tensor(H['peeled']) and len(H['peels'])==5
 x=sp.symbols('x:13');M=sp.zeros(8,8);A=sp.zeros(13,64)
 for (h,i,j),z in X.items():M[i,j]+=x[h]*z;A[h,8*i+j]=z
 assert A.rank()==13
 Z=next(Z for Z in json.loads(Path('FMM-A1439-physical-core-secant-obstruction-result.json').read_text()) if Z['packet']==11)
 for C in Z['degree2_list']:
    D=sum(sp.Rational(u['coefficient'])*M.extract(u['rows'],u['cols']).det(method='berkowitz') for u in C['minors'])
    assert not sp.expand(D-sp.sympify(C['polynomial']))
 assert {C['polynomial']for C in Z['degree2_list']}=={'x3**2','x4**2'}
 S=json.loads(Path('FMM-A1369-fast-two-plus-frontier-cores-result.json').read_text())['cores']
 F={tuple(u['indices']):u for u in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())}
 from fmm_a1237_portal_native_shears import evaluation,A as chart
 stock=evaluation(chart['base']);ranks={}
 for U in S:
    J=U['remaining']
    if not 0<len(J)<=6:continue
    V=cp([[[i,str(v)]for i,v in W.items()]for W in stock[j]]for j in J);r=[]
    for h in range(3):
        q,p=(h+1)%3,(h+2)%3;ax=sorted({t[h]for t in V});bx=sorted({(t[q],t[p])for t in V})
        rows={a:i for i,a in enumerate(ax)};cols={a:i for i,a in enumerate(bx)}
        mat=sp.SparseMatrix(len(ax),len(bx),{(rows[t[h]],cols[t[q],t[p]]):v for t,v in V.items()})
        r.append(mat.rank())
    print(J,r,flush=True)
    k0=max(r);K=[]
    if k0<len(J):
        import math
        for h in range(3):
            q,p=(h+1)%3,(h+2)%3;ax=sorted({t[h]for t in V});b0=sorted({t[q]for t in V});b1=sorted({t[p]for t in V})
            axis={a:i for i,a in enumerate(ax)};b0={a:i for i,a in enumerate(b0)};b1={a:i for i,a in enumerate(b1)}
            for d in (1,2):
                U=list(it.combinations(range(len(ax)),d));W=list(it.combinations(range(len(ax)),d+1));wi={w:i for i,w in enumerate(W)}
                M0=sp.MutableSparseMatrix(len(W)*len(b1),len(U)*len(b0),{})
                for i,u in enumerate(U):
                    for t,z in V.items():
                        k=axis[t[h]]
                        if k in u:continue
                        j=wi[tuple(sorted((*u,k)))];M0[j*len(b1)+b1[t[p]],i*len(b0)+b0[t[q]]]+=z*(-1)**sum(v>k for v in u)
                q0=M0.to_DM().rank();dd=math.comb(len(ax)-1,d)
                K.append([h,d,q0,dd]);k0=max(k0,(q0+dd-1)//dd)
                if k0>=len(J):break
            if k0>=len(J):break
    print('final lower',k0,K,flush=True)
    assert k0==len(J)
    ranks[str(J)]=dict(flat=r,koszul=K)
 with Path('FMM-A1441-independent-nineteen-core-and-small-static-result.json').open('x')as file:
    json.dump(dict(physical_active_slots=H['origin'],peels=5,exact_residual_rank=14,exact_active_rank=19,polynomials=2,small_cores=ranks),file,indent=2)
if __name__=='__main__':main()
