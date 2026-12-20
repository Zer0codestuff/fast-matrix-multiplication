"""Full simultaneous fifth-order lift in the exact DPS201 tangent slice."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from flint import nmod_mat,fmpz_mat
from fractions import Fraction as F
from math import lcm
import numpy as np
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data,physical,frac

def run(name,P):
    J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[]
    F0,D=get_data(name);assert D==J['reference_common_denominator'];A,_,_=physical(F0);A=np.array(A,dtype=np.int64)
    d=len(J['vectors']);F0=np.array(F0,dtype=np.int64).reshape((3,48,16));Z0={}
    for i,S in enumerate(J['vectors']):
        v=np.zeros(2304,dtype=np.int64)
        for j,x in S:v[j]=int(x)
        Z0[(i,)]=v.reshape((3,48,16))
    Low=[json.loads(Path(f'DPS48-FULL-TANGENT-{name}-{k}-ORDER-EXACT.json').read_bytes())['lifts']for k in ('SECOND','THIRD','FOURTH')]
    den2,den3,den4=[lcm(*(int(R['denominator'])for R in Q))for Q in Low]
    Dens=[1,1,den2,den3,den4];den=lcm(den2*den2,den3*den2,den4)
    B=[{():F0},Z0]
    for Q,z in zip(Low,Dens[2:],strict=True):
        M={}
        for R in Q:
            L=np.zeros(2304,dtype=np.int64);w=z//int(R['denominator'])
            for i,v in R['sparse']:L[i]=w*int(v)
            M[tuple(R['pair'])]=L.reshape((3,48,16))
        B.append(M)
    t0=time.monotonic();Z=[];mags=[max(int(np.abs(V).max())for V in Q.values())for Q in B]
    M=list(combinations_with_replacement(range(d),5))
    S0=sorted(set(tuple(z.count(i)for i in range(3))for z in product(range(3),repeat=5)))
    Sz=[q for q in S0 if max(q)<=4]
    assert 243*48*max(mags[a]*mags[b]*mags[c]*(den//(Dens[a]*Dens[b]*Dens[c]))for a,b,c in Sz)<2**62
    for R in M:
        V=np.zeros((16,16,16),dtype=np.int64);sets=set()
        for u in product(range(3),repeat=5):
            q=tuple(tuple(r for r,a in zip(R,u,strict=True)if a==i)for i in range(3))
            if q in sets or max(map(len,q))==5:continue
            sets.add(q);a,b,c=map(len,q);w=den//(Dens[a]*Dens[b]*Dens[c])
            V+=w*np.einsum('ri,rj,rk->ijk',B[a][q[0]][0],B[b][q[1]][1],B[c][q[2]][2],optimize=True)
        Z.append(-V.reshape(4096))
    Z=np.asarray(Z,dtype=np.int64).T
    print('quintic rhs',len(M),'den',den,'magnitude',int(np.abs(Z).max()),'seconds',time.monotonic()-t0,flush=True)
    residue=None;mod=1;s0=None;L=[]
    for p in P:
        K=np.load(f'DPS48-FULL-JACOBIAN-INVERSE-{name}-p{p}.npz');co=K['cols'].tolist();pr=K['rows'].tolist()
        I=nmod_mat(K['inverse'].astype(np.int64).tolist(),p)
        U=I*nmod_mat((Z[pr]%p).tolist(),p)
        H=nmod_mat((A[:,co]%p).tolist(),p)*U-nmod_mat((Z%p).tolist(),p)
        err=sum(bool(z)for z in H.entries())
        E=dict(prime=p,rank=len(co),checked=H.nrows()*H.ncols(),nonzero=err);L.append(E);print(E,'seconds',time.monotonic()-t0,flush=True)
        if err:
            cols=[list(R)for j,R in enumerate(M)if any(H[i,j]for i in range(H.nrows()))]
            Path(f'DPS48-FULL-TANGENT-{name}-FIFTH-OBSTRUCTION-p{p}.json').write_text(json.dumps(dict(**E,monomials=cols),indent=2)+'\n')
            return
        if s0 is None:s0=co
        else:assert co==s0
        W=[[int(x)for x in V]for V in U.tolist()]
        if residue is None:residue=W;mod=p
        else:
            c=pow(mod,-1,p)
            for x,y in zip(residue,W,strict=True):
                for i,u in enumerate(x):x[i]=u+mod*((y[i]-u)*c%p)
            mod*=p
    def reconstruct():
        for integral in (True,False):
            W=[];sc=[];R=[]
            for j,R0 in enumerate(zip(*residue,strict=True)):
                U=[F(v if v<=mod//2 else v-mod)for v in R0]if integral else [frac(v,mod)for v in R0]
                e=lcm(*(x.denominator for x in U));Q=[int(x*e)for x in U];sc.append(e);W.append(Q)
            R=fmpz_mat(A[:,s0].tolist())*fmpz_mat(W).transpose()
            S=fmpz_mat([[int(z)*w for z,w in zip(U,sc,strict=True)]for U in Z])
            if S==R:
                print('exact', 'integral'if integral else 'rational','max',max(abs(x)for V in W for x in V),flush=True)
                O=[]
                for j,Q in enumerate(W):
                    O.append(dict(pair=M[j],denominator=str(sc[j]*den),sparse=[(k,str(s))for k,s in zip(s0,Q,strict=True)if s]))
                return O
        raise ArithmeticError('no exact match')
    W=reconstruct();H=dict(source=name,variables=d,lifts=W,checking=L,arithmetical_checks=4096*len(M),scope='all degree-five coefficients lift in the normalized ambient chart, simultaneously over Q')
    Path(f'DPS48-FULL-TANGENT-{name}-FIFTH-ORDER-EXACT.json').write_text(json.dumps(H,separators=(',',':'))+'\n')
    print({k:v if k!='lifts' else len(v)for k,v in H.items()},time.monotonic()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],list(map(int,sys.argv[2:])))
