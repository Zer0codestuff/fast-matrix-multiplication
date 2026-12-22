"""Joint three-slice commutator minors for the shared-cube pencils."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices,const_norm
z=sp.Symbol('t')
def run(S,L):
 X=tensor(S);I=marginal_pivots(X);Z,d=compact(X);W=[sp.Matrix([Q(L.get(i,0))for i in J])for J in I]
 cert=[];gcd=None;v0=0;rr=random.Random(1476)
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;M=matrices(Z,d,h);N,ref=const_norm(M,W[h]);P=W[a]*W[b].T*N.inv()
    B=[A*N.inv()+W[h][i]*z*P for i,A in enumerate(M)]
    V=[sp.eye(7)[:,i]for i in range(7)]+[sp.Matrix([rr.randint(-1,1)for i in range(7)])for j in range(5)]
    Y=[sum((q*A for q,A in zip(u,B)),sp.zeros(7))for u in V]
    E={(i,j):(Y[i]*Y[j]-Y[j]*Y[i]).applyfunc(sp.expand) for i,j in it.combinations(range(len(Y)),2)}
    for q in it.combinations(range(len(Y)),3):
        F=[E[i,j]for i,j in it.combinations(q,2)]
        for side in (0,1):
            A=sp.Matrix.hstack(*(F if not side else [M.T for M in F]))
            for s in (1,-1,2,-2):
                k=list(A.subs(z,s).rref()[1]);v0=max(v0,len(k))
                if len(k)<7:continue
                f=sp.Poly(A[:,k].det(method='berkowitz'),z,domain=sp.QQ)
                if f.is_zero:continue
                g=f.monic()if gcd is None else sp.gcd(gcd,f).monic()
                if gcd is None or g!=gcd:
                    gcd=g;cert.append(dict(h=h,ref=list(map(str,ref)),triples=[list(map(str,V[i]))for i in q],side=side,column=k,poly=str(f.as_expr()),running_gcd=str(g.as_expr())))
                    print('gcd',g.as_expr(),'axis',h,'triples',q,flush=True)
                break
            if gcd is not None and gcd.degree()<=1 and gcd.nth(0)==0:break
            if gcd is not None and gcd.degree()==0:break
        else:continue
        break
    if gcd is not None and (gcd.degree()==0 or gcd.degree()==1 and gcd.nth(0)==0):break
 print('maximum',v0,flush=True)
 return dict(certs=cert,max_sample_rank=v0,gcd=None if gcd is None else str(gcd.as_expr()))
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 L={15:Q(1),20:Q(1)};F=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];R=run(A,L)
    F.append(R);print('side',i,R,flush=True)
 with Path('FMM-A1476-shared-cube-triple-commutator-obstruction-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
