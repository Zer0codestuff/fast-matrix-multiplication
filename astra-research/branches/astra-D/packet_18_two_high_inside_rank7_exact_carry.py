"""When p lies in the residue and the simple AC lines plus p span dimension seven."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json
import numpy as np
from packet_18_two_high_inside_carry import D,P,tangent,mat,subsolve,rank,echelon,projective
from packet_18_two_high_inside_helper_screen import quick,quotient_map,tp,lift,bal
from packet_18_two_high_pairspace_mod9 import smith,elimination,exact_system
from packet_18_one_clean_from_exterior import solve

def main():
    sh=P.ZZ.shape;da,db,dc=P.ds
    L=list(D.L0.values());S=mat(D.B)
    E1=[np.eye(d,dtype=np.int64) for d in sh]
    TR=[mat(tangent(a,c)) for _,a,c in L]
    F0=P.ZZ.transpose(1,2,0).reshape(sh[1],-1)
    ws,EE,C=smith(F0.T.tolist());EE=np.array(EE,dtype=np.int64)
    assert len(EE)==8
    SC=Counter();witness=[];R=[]
    B0=json.load(open('packet_18_two_high_inside_rank7_result.json'))['rows']
    todo={(t['extension'],t['base'],None if t['h'] is None else tuple(t['h'])) for t in B0 if t['pass_quick_carry']}
    exset={t[0] for t in todo}
    print('targeted extensions',len(exset),'base planes',len(todo),flush=True)
    for ex,(e,H) in enumerate(D.GG.items()):
        if ex not in exset:continue
        V=[*L,*H];A0=mat(echelon([v for v,*_ in V]));r=len(A0)
        e0=next((x for x in H if x[0] not in D.L0))
        _,aa,cc=e0;ee=np.outer(lift(cc,sh[2]),lift(aa,sh[0])).ravel()
        U=np.array([*EE,ee]);UT=P.basis(U%3)
        cs=[]
        if len(UT)==9:
            for _,a0,c0 in V:
                a=lift(a0,sh[0]);c=lift(c0,sh[2]);z=np.outer(c,a).ravel()
                assert not any(P.quotient(z,UT))
                coeff=subsolve(z%3,U%3);carry=z-coeff@U;assert not (carry%3).any()
                E=P.basis([*UT.values(),*tangent(a,c)])
                if not coeff[-1]:
                    cs.append(None if any(P.quotient(carry//3%3,E)) else np.zeros((0,len(z)+1),dtype=np.int64))
                else:cs.append(exact_system(E,carry//3*coeff[-1]%3))
        else:
            assert len(UT)==8
            cs=[np.zeros((0,len(ee)+1),dtype=np.int64) for t in V]
            SC['extension_inside_W8']+=1
        good=[j for j,v in enumerate(cs) if v is not None]
        if len(good)<7 or rank([V[i][0] for i in good])<7:
            SC['pruned_individual']+=1;continue
        Pi=P.basis(A0)
        Q=[P.quotient(v,Pi) for v in S]
        X=mat([subsolve(v,A0) for v,*_ in V])
        ps=range(len(L))
        if r==7:
            Wlist=[(None,good)]
        else:
            assert r==8
            Wlist=[]
            for h in projective(8):
                idx=[j for j in np.flatnonzero(X@mat(h)%3==0).tolist() if j in good]
                if len(idx)>=7 and rank(X[idx,:])==7:Wlist.append((h,idx))
        for h,idx in Wlist:
            W=mat(echelon([V[i][0] for i in idx]));assert len(W)==7
            SC['plane_after_individual']+=1
            M=P.basis(W)
            S0=mat([P.quotient(v,M) for v in S])
            n=rank(S0);assert n==1
            g=next(f for f in S0 if f.any());j=np.flatnonzero(g).tolist()[0]
            bv=S0[:,j]*g[j]%3
            b=lift(bv,sh[1]);oo=[]
            for m in ps:
                if m not in idx or (ex,m,h) not in todo:continue
                _,a0,c0=L[m];a,c=lift(a0,sh[0]),lift(c0,sh[2])
                T0=TR[m];K0=mat([P.quotient(f,M) for f in T0])
                K1=[]
                for l,f in enumerate(K0):
                    if rank([*K0[K1,:],f])>len(K1):K1.append(l)
                if any(P.quotient(g,P.basis(K0))):continue
                tau=subsolve(g,K0[K1,:])@T0[K1,:]%3
                assert not ((g-np.array(P.quotient(tau,M)))%3).any()
                V0=(S-bv[:,None]*tau[None,:])%3
                X0=mat([subsolve(v,W) for v in V0]);xx=mat([subsolve(V[i][0],W) for i in idx])
                Qm=[quotient_map(bal(t)) for t in (a,b,c)]
                Z=np.einsum('ai,bj,ck,ijk->abc',*Qm,P.ZZ)
                seen=set();ng=0;skips=0
                SC['base_plane']+=1
                for jj in combinations([i for i in idx if i!=m],6):
                    U0=[m,*jj]
                    if rank([V[i][0] for i in U0])!=7:continue
                    if elimination(np.concatenate([cs[i] for i in U0])) is None:
                        SC['pruned_simultaneous']+=1;continue
                    G=[V[i][0] for i in U0]
                    BA=mat([subsolve(v,G) for v in V0]).T
                    T=[]
                    for t,z in enumerate(U0[1:],1):
                        _,aa,cc=V[z]
                        f=[lift(u,s) for u,s in zip([aa,BA[t],cc],sh)]
                        T.append(tuple(q@bal(t0)%3 for q,t0 in zip(Qm,f)))
                    sig=tuple(sorted(tuple(tuple(v) for v in z) for z in T))
                    if sig in seen:continue
                    seen.add(sig)
                    C=Z-sum((tp(*(bal(t) for t in u)) for u in T),np.zeros_like(Z))
                    assert not (C%3).any()
                    C=C//3%3
                    q=quick(C,T);SC['basis_cases']+=1
                    if max(q)<=1:
                        ng+=1
                        rr=solve(C,T,q);SC['pass_exact_carry']+=bool(rr['possible']);SC['exact_carry_tested']+=1
                        if rr['possible']:
                            witness.append(dict(extension=ex,base=m,ids=jj,h=h,shape=Z.shape,ranks=q,exact_clean=rr,carry=C.tolist(),simple_factors=[[[int(w) for w in y] for y in t] for t in T]))
                    else:skips+=1
                row=dict(extension=ex,base=m,h=h,rank_segre_hull=r,skips=skips,pass_quick_carry=ng)
                R.append(row)
                SC['pass_quick_carry']+=ng
                if len(R)%20==0:print(len(R),row,dict(SC),flush=True)
        if ex%256==0:print('at extension',ex,dict(SC),flush=True)
    obj=dict(scope='compact residue marginals; p in S, simple AC lines and p span dimension 7; exact no helpers, mod9 saturated pair-space + projected carry' ,counts=dict(SC),witnesses=witness,rows=R)
    Path('packet_18_two_high_inside_rank7_exact_carry_result.json').write_text(json.dumps(obj,indent=2,default=lambda u:int(u))+'\n')
    print(dict(SC),flush=True)
if __name__=='__main__':main()
