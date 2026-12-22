"""Balanced contractions of packet tensors, invariant under all permitted native shears."""
from pathlib import Path
from fractions import Fraction as Q
import functools,collections as co,itertools as it,json
import sympy as sp
from fmm_a1253_balanced_six_trace_newton import Eval,decode
from fmm_a1247_generic_toric_cycle_obstruction import exactpositive
import fmm_a1237_portal_native_shears as m
def restricted(disabled):
    T=[]
    for F in m.TAPE:
        E=[]
        for U in F:
            P={}
            for i,L in U.items():
                D=co.defaultdict(Q)
                for ex,v in L:D[tuple(0 if k in disabled else u for k,u in enumerate(ex))]+=v
                if any(D.values()):P[i]=[(a,v)for a,v in D.items()if v]
            E.append(P)
        T.append(E)
    return T
def packet_trace(W,A,B,k):
    R=co.defaultdict(Q)
    for i,j in it.product(A,B):
        for e,c in W(min(i,j),max(i,j),k).items():R[e]+=c
    return {e:v for e,v in R.items() if v}
def specialscalar(P):
    S=sp.symbols('s');B=sp.Poly(sum(sp.Rational(v)*S**e[6]for e,v in P),S)
    if B.is_zero:return False
    return all(C.degree()==1 and -C.nth(0)/C.nth(1)in (-1,0,1)for C,r in B.factor_list()[1])
def main():
    H=json.loads(Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').read_text())
    out=[]
    for f,G in enumerate(Z for Z in H if Z['mode']=='ord'):
        P=G['partition'];D=G['disabled'];T=restricted(D)
        for ctr in (None,-1,1,0):
            Q0=Eval(ctr=ctr,tape=T)
            fun=functools.lru_cache(maxsize=60000)(Q0.trace)
            Cand={}
            for i,j in it.combinations_with_replacement(range(len(P)),2):
                for v in range(4):
                    U=packet_trace(fun,P[i],P[j],v)
                    W=[(decode(e),a%Q0.p)for e,a in U.items()if a%Q0.p]
                    K={e[:6]+e[7:]for e,a in W}
                    if len(K)==1:
                        e=next(iter(K));z=tuple(sorted(E[6]for E,a in W))
                        Cand.setdefault((e,z),[]).append((i,j,v))
            Q1=Eval(p=None,ctr=ctr,tape=T);ex=functools.lru_cache(maxsize=4000)(Q1.trace);L=[]
            for (e,z),V in Cand.items():
                for (i,j,k)in V[:4]:
                    U=packet_trace(ex,P[i],P[j],k)
                    B=[(decode(a),v)for a,v in U.items()]
                    if B and all(E[:6]+E[7:]==e for E,a in B):
                        L.append(dict(packet_pair=[i,j,k],exponents=[[x,str(z)]for x,z in sorted(B)],
                                      safe_zero=(ctr is not None or specialscalar(B))))
                        break
            for sign in ((-1,1)if ctr is None else (1,)):
                off=6*(bool(ctr) or sign==-1)*(2 if not ctr else 1);exs=[];traces=[]
                for A in L:
                    if ctr is None and not A['safe_zero']:continue
                    Z=A['exponents'];a=(min if sign==1 else max)(E[6]for E,v in Z)
                    c=list(Z[0][0]);c[6]=a-off;exs.append(c);traces.append(A)
                if ctr or ctr is None:exs.append([sign*(j==6)for j in range(12)]);traces.append(dict(sign=sign))
                F={};un=[]
                for j in range(12):
                    if j in D or ctr==0 and j==6:continue
                    for a in (-1,1):
                        z=exactpositive(exs,[a*(j==k)for k in range(12)])
                        if z is None:un.append((j,a))
                        else:F[str((j,a))]=[[traces[i],w]for i,w in z]
                print(f,ctr,sign,'disabled',D,'robust',len(traces),'proofs',len(F),'unproven',un,flush=True)
                out.append(dict(partition=f,center=ctr,sign=sign,disabled=D,proofs=F,unproven=un))
    with Path('FMM-A1307-balanced-packet-invariant-newton-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
