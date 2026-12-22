"""Simultaneous 2−4-pole endpoint torsors, global shared-target deficit."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import quotient
from fmm_a1279_singular_endpoint_target_deficit import dirs,test
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1276_nonlinear_pole_free_second_order_pilot import madd,modpoly
def coordinates(S,g,h):
    D={}
    def decompose(V):
        X=V.copy(); K={}
        for i,(V,L)in D.items():
            c=X.get(i,0)
            if c:m.add(X,V,-c);m.add(K,L,c)
        return X,K
    for i,F in enumerate(S):
        U=outer(F[g],F[h]);R,B=decompose(U);assert R
        K={i:Q(1)};m.add(K,B,-1)
        k=min(R);a=R[k]
        D[k]=({j:v/a for j,v in R.items()},{j:v/a for j,v in K.items()})
    return decompose
def calc(ids,base,Y,pr):
    K=set(ids);V=[]
    for i in ids:
        A,B=base[i]
        U={j:a for j,a in A.items()if j in K}
        if pr:madd(U,{i:1},1)
        else:m.add(U,{i:Q(1)},1)
        U.update({154+j:a for j,a in B.items()});V.append(U)
    L=[{i:v for i,v in T.items()if i in K}for T in Y]
    return V,L
def main():
    q=int(sys.argv[1]);H=json.loads(Path('FMM-A1292-portfolio-new-seed-jacobians-result.json').read_text())[q]
    prefix=Path(H['source']).stem
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path(f'FMM-A1293-krylov-new-seed-{q}-result.json').read_text())
    out=[]
    for G in R:
        h,g=G['fixed'],G['varied'];U=dirs(S,K,h,g);P0=coordinates(S,g,h)
        b=3-h-g
        Y=[{i:F[b][k]for i,F in enumerate(S)if k in F[b]}for k in range(36)]
        YM=[modpoly(X)for X in Y];R0=[]
        for E in G['exceptions']:
            t=Q(E['t']);j=E['direction'];X=U[j]
            X={k:t*v for k,v in X.items()if k//108 in E['active'] and (k%108)//36==g}
            Z=co.defaultdict(dict)
            for k,v in X.items():
                i,j0=divmod(k,108);Z[i][j0%36]=v
            A={}
            for i,V in Z.items():
                E0,G0=P0(outer(V,S[i][h]));A[i]=(G0,E0)
            B={i:(modpoly(V),modpoly(W))for i,(V,W)in A.items()}
            R0.append((E,X,A,B))
        C=co.Counter();cand=[]
        for ww in range(2,min(4,len(R0))+1):
            for J in it.combinations(range(len(R0)),ww):
                if len({R0[j][0]['direction']for j in J})!=ww:continue
                if ww==4 and not all(R0[j][0]['integrates']for j in J):continue
                M=co.defaultdict(lambda:({},{}))
                for j in J:
                    for i,(A,B)in R0[j][3].items():madd(M[i][0],A,1);madd(M[i][1],B,1)
                ids=sorted(i for i,(A,B)in M.items()if A or B)
                if len(ids)>54:continue
                V,W=calc(ids,M,YM,m.P)
                saved=len(ids)-len(dependencies(V+W,m.P)[0])
                C[ww,saved]+=1
                if saved>0:
                    X={}
                    J0=co.defaultdict(lambda:({},{}))
                    for j in J:
                        m.add(X,R0[j][1],1)
                        for i,(A,B)in R0[j][2].items():m.add(J0[i][0],A,1);m.add(J0[i][1],B,1)
                    ids=sorted(i for i,(A,B)in J0.items()if A or B)
                    V,W=calc(ids,J0,Y,None);value=len(ids)-len(dependencies(V+W)[0])
                    z=dict(axis=h,varied=g,width=ww,chosen=[R0[j][0]for j in J],mod_saved=saved,exact_saved=value)
                    cand.append(z)
                    if value>0:
                        print('joint slack',z,flush=True)
                        d,p,w=test(S,X,h,g,Q(1))
                        assert d-p==value
                        if w:
                            S1,L=w;z['length']=len(S1);z['added']=L
                            m.dump_tape(f'A1236/joint-{prefix}-end-{h}-{g}-{len(cand)}-exact-{len(S1)}.json',S1,z.copy())
                            print('exact formula',z,flush=True)
                            if len(S1)<=152:raise SystemExit('verified 152 or below')
        print(h,g,dict(C),'candidates',len(cand),flush=True)
        out.append(dict(h=h,g=g,counts=[[list(k),v]for k,v in sorted(C.items())],candidates=cand))
    with Path(f'FMM-A1294-joint-new-seed-{q}-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
