"""Enumerate forced rays in the three marginal rank drops of A1517."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read

def v(u):
    return sp.SparseMatrix(36,1,{(i,0):x for i,x in u.items()})

def main():
    H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
    G=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text())['packets']
    cert=json.loads(Path('FMM-A1517-native-bridge-packet-bases-result.json').read_text())
    e={j:next((h for h in range(3)if sp.Matrix.hstack(*(v(T[i][h])for i in g)).rank()==1),None)for j,g in enumerate(G)if len(g)>1}
    K=[]
    for D in cert['live']:
        loc=dict(D['parts']);R={j:[None]*3 for j,n in loc.items() if len(G[j])==2 and n==1}
        for h in range(3):
            if any(n==2 and h==e[j]for j,n in loc.items()):continue # automatic projected rank drop
            cols=[];keys=[]
            for j,n in loc.items():
                I=G[j];U=[I[0]] if h==e.get(j) else I
                for m,i in enumerate(U):
                    cols.append(v(T[i][h]));keys.append((j,m))
            A=sp.Matrix.hstack(*cols);Z=A.nullspace()
            assert len(Z)==1,(D['parts'],h,len(Z))
            z=Z[0]
            Q={}
            for (j,m),x in zip(keys,z):
                Q.setdefault(j,[]).append(x)
            for j in R:
                if h!=e[j] and any(Q[j]):R[j][h]=Q[j]
        ok=True;dets=[]
        for j,W in R.items():
            a,b=(e[j]+1)%3,(e[j]+2)%3
            # Gauge product `f_h(1) d_1+d_2`: common projected vectors
            # may differ by non-unit factors in the file.
            f=[v(T[i][e[j]])for i in G[j]]
            i=next(i for i,x in enumerate(f[0])if x)
            lam=f[1][i]/f[0][i];assert f[1]==lam*f[0]
            if W[a] is not None and W[b] is not None:
                dot=W[a][0]*W[b][0]+W[a][1]*W[b][1]/lam
                if not dot:ok=False
                dets.append([j,str(dot)])
        row=dict(parts=D['parts'],axes=R,ok=ok,nonorthogonal=dets)
        K.append(row)
        print(D['parts'],'ok',ok,'rays',R,'dot',dets,flush=True)
    with Path('FMM-A1518-native-bridge-forced-rays-result.json').open('x')as file:json.dump(K,file,indent=2,default=str)
if __name__=='__main__':main()
