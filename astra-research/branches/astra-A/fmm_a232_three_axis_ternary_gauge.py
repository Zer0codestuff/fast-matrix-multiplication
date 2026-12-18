"""Three-axis global unimodular ternary search with rank-one envelopes and exact pair matching."""
from fmm_a230_complete_two_axis_ternary_gauge import *
from fmm_a225_even_support_minimum_local import indices
from functools import lru_cache

def rank2(X):
 B={}
 for x in X:
    while x:
        h=x.bit_length()-1
        if h not in B:B[h]=x;break
        x^=B[h]
 return len(B)

def iterator(R,S,d):
 P=R@S.T;nr,ns=len(R),len(S);Z=[sum((int(w)&1)<<i for i,w in enumerate(x)) for x in R];W=[sum((int(w)&1)<<i for i,w in enumerate(x)) for x in S];
 zr=[sum(1<<int(j) for j in np.flatnonzero(P[i]==0)) for i in range(nr)];zs=[sum(1<<int(i) for i in np.flatnonzero(P[:,j]==0)) for j in range(ns)];
 pairs=[[(int(i),1 if P[i,j]==1 else -1) for i in np.flatnonzero(np.abs(P[:,j])==1)] for j in range(ns)];
 @lru_cache(maxsize=16384)
 def rs(mask):return rank2(W[i] for i in indices(mask))
 @lru_cache(maxsize=16384)
 def rr(mask):return rank2(Z[i] for i in indices(mask))
 def rec(U,V,J):
    n=len(J);need=d-n
    if not need:yield J;return
    if min(U.bit_count(),V.bit_count())<need or rs(U)<need or rr(V)<need:return
    while U:
       w=U&-U;U^=w;j=w.bit_length()-1
       if U.bit_count()+1<need:break
       for i,s in pairs[j]:
          if not(V>>i&1):continue
          X=U&zr[i];Y=V&zs[j]
          if min(X.bit_count(),Y.bit_count())<need-1:continue
          yield from rec(X,Y,J+[(i,int(j),s)])
 return rec((1<<ns)-1,(1<<nr)-1,[])

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('envelopes',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=65);p.add_argument('--first-basis-cap',type=int,default=12000);p.add_argument('--last-basis-cap',type=int,default=4800);a=p.parse_args();start=time.monotonic();n,T=data0(a.seed);A=json.loads(a.envelopes.read_bytes())['results'];R=[np.array(x['R'],dtype=np.int64) for x in A];S=[np.array(x['S'],dtype=np.int64) for x in A]
 W=T[2];picked=1;seen={};count=Counter();record=[];best=None;complete=True
 for I in iterator(R[1],S[1],n[1]):
    if time.monotonic()-start>a.seconds or count['axis1_bases']>=a.first_basis_cap:complete=False;break
    P1=np.array([R[1][i] for i,j,z in I]);S1=np.array([S[1][j]*z for i,j,z in I]).T;assert np.array_equal(P1@S1,np.eye(n[1],dtype=np.int64));count['axis1_bases']+=1
    U=np.einsum('rij,jk->rik',T[0],S1,dtype=np.int64);V=np.einsum('ij,rjk->rik',P1,T[1],dtype=np.int64)
    L=tuple(np.flatnonzero(np.max(np.abs(R[0]@U.transpose(0,2,1).reshape(-1,n[0]).T),axis=1)<=1).tolist());K=tuple(np.flatnonzero(np.max(np.abs(S[2]@V.reshape(-1,n[2]).T),axis=1)<=1).tolist());
    if len(L)<n[0] or len(K)<n[2]:count['independent_factor_impossible']+=1;continue
    q=L,K
    if q in seen:count['reused_independent_envelopes']+=1;continue
    if fmpz_mat(R[0][list(L)].tolist()).rank()<n[0] or fmpz_mat(S[2][list(K)].tolist()).rank()<n[2]:count['independent_factor_impossible']+=1;seen[q]=dict(impossible=True);continue
    count['remaining_envelope_cases']+=1;G=R[0][list(L)];H=S[2][list(K)];cap=False;checked=0;uni=0;nodes=0;found=None
    # Enumerate smaller complete basis family, then exact compatibility on the opposite physical index.
    s0=math.comb(len(L),n[0]);s1=math.comb(len(K),n[2]);side=s1<s0
    for M in combinations(H if side else G,n[2] if side else n[0]):
        if checked>=a.last_basis_cap or time.monotonic()-start>a.seconds:cap=True;break
        checked+=1;X=np.array(M,dtype=np.int64).T if side else np.array(M,dtype=np.int64);U0=inversion(X)
        if U0 is None:continue
        uni+=1
        if side:
            if np.max(np.abs(np.array(A[2]['raw_left'],dtype=np.int64)@U0.T))>1:continue
            W0=np.einsum('ij,rjk->rik',U0,W,dtype=np.int64)
            F0=S[0][np.max(np.abs(S[0]@W0.reshape(-1,n[0]).T),axis=1)<=1]
            B0,n0,flag,_=search(G,F0,n[0],3);nodes+=n0
            if flag:cap=True;continue
            if B0 is None:continue
            P0=np.array([G[i] for i,j,z in B0]);S0=np.array([F0[j]*z for i,j,z in B0]).T;P2=U0;S2=X
        else:
            if np.max(np.abs(np.array(A[0]['raw_right'],dtype=np.int64)@U0))>1:continue
            W0=np.einsum('rij,jk->rik',W,U0,dtype=np.int64)
            F0=R[2][np.max(np.abs(R[2]@W0.transpose(0,2,1).reshape(-1,n[2]).T),axis=1)<=1]
            B0,n0,flag,_=search(F0,H,n[2],3);nodes+=n0
            if flag:cap=True;continue
            if B0 is None:continue
            P2=np.array([F0[i] for i,j,z in B0]);S2=np.array([H[j]*z for i,j,z in B0]).T;P0=X;S0=U0
        B0=[P0,P1,P2];B1=[S0,S1,S2];F=[np.einsum('ij,rjk,kl->ril',B0[i],t,B1[(i+1)%3],dtype=np.int64) for i,t in enumerate(T)];assert max(np.abs(w).max() for w in F)<=1
        m=len(T[0]);A0=[w.astype(np.int64).reshape(m,-1) for w in T];L0=[w.reshape(m,-1) for w in F];assert np.array_equal(ev(A0),ev(L0));
        path=a.out.with_name(a.out.stem+'-TERNARY-EXACT.json');
        with path.open('x') as x:json.dump(dict(n=n,m=m,**{z:L0[i].tolist() for i,z in enumerate('uvw')}),x,separators=(',',':'));x.write('\n')
        best=dict(path=str(path),bases=[q.tolist() for q in B0]);break
    R0=dict(first_secondary_cardinality=len(L),second_secondary_cardinality=len(K),basis_trials=checked,unimodular=uni,dual_nodes=nodes,complete=not cap)
    seen[q]=R0;record.append(R0)
    if cap:count['unfinished_last_cases']+=1
    if count['remaining_envelope_cases']%10==0:print(dict(counts=count,last=R0),flush=True)
    if best:break
 with a.out.open('x') as o:json.dump(dict(source=str(a.seed),envelopes=str(a.envelopes),counts=count,complete_first_basis_enumeration=complete,
    exact_ternary=best,complete_three_axis_exclusion=complete and not count['unfinished_last_cases'] and best is None,case_summaries=record,
    scope='All unimodular coordinate basis changes in the three physical spaces when marked complete. Purely global gauge search; unrelated local tensor rewrites are not excluded.'),o,indent=2);o.write('\n')
 print(dict(counts=count,complete=complete,exact_ternary=best),flush=True)
if __name__=='__main__':main()
