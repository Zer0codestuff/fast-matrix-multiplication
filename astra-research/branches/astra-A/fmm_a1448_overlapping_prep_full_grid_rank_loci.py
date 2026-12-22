"""One exact scalar prep flip then arbitrary shared-factor bank bases.
Complete for rational prep parameter on the explicitly tested seeds.
"""
from pathlib import Path
import itertools as it,json,collections as co,time
from fractions import Fraction as Q
import sympy as sp
from fmm_a1237_portal_native_shears import ray,add
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies,envelope
from fmm_a1445_exact_finite_flip_breakpoints import read,roots,diff
from fmm_a1446_disjoint_flip_rankone_updates import groups

def hgroup(S0,S1,h):
    G=co.defaultdict(list);moved=[]
    for i,(F0,F1) in enumerate(zip(S0,S1)):
        a,b=F0[h],F1[h]
        k=ray(a)if ray(a)==ray(b)else ('generic',i)
        if k[0]=='generic':moved.append(i)
        G[k].append(i)
    assert len(moved)<=1
    return G,moved

def detect_generic(S0,S1,h,G):
    a,b=(h+1)%3,(h+2)%3
    R=[];U=[]
    for I in G.values():
      for i,j in it.product(I,repeat=2):
        A=outer(S0[i][a],S0[j][b]);B=diff(outer(S1[i][a],S1[j][b]),A)
        if B:U.append((A,B))
        else:R.append(A)
    if not U:return 0,[],False,'1'
    P=pivots(R);assert len(P)==len(R)
    V=[(residue(A,P),residue(B,P))for A,B in U]
    D=sorted(set().union(*(A.keys()|B.keys()for A,B in V)))
    vrows=[{i:A[j]for i,(A,B)in enumerate(V)if A.get(j,0)}for j in D]
    K,Krel=dependencies(vrows);J={max(x)for x in Krel};J=[k for k in range(len(D))if k not in J]
    assert len(J)==len(V)
    t=sp.Symbol('t')
    M=sp.Matrix([[sp.Rational(A.get(D[j],0))+sp.Rational(B.get(D[j],0))*t for A,B in V]for j in J])
    f=sp.Poly(M.det(method='berkowitz'),t,domain=sp.QQ);assert f.nth(0)
    rat=list(sp.polys.polytools.ground_roots(f,t))
    E=[]
    for r in rat:
        Qr=Q(r);cols=[]
        for A,B in V:
            W=A.copy();add(W,B,Qr);cols.append(W)
        dep=dependencies(cols)[1]
        if dep:E.append((Qr,len(dep)))
    nonrational=f.degree()>sum(sp.polys.polytools.ground_roots(f,t).values())
    return f.degree(),E,nonrational,str(f.as_expr())

def critical_contacts(S0,S1,h,moved):
    T=set()
    for i in moved:
        A=S0[i][h];B=diff(S1[i][h],S0[i][h])
        for j,G in enumerate(S0):
            if j==i:continue
            F=G[h];k=min(F);U=A.copy();V=B.copy()
            add(U,F,-A.get(k,0)/F[k]);add(V,F,-B.get(k,0)/F[k])
            R=roots([(U.get(z,0),V.get(z,0),0)for z in U.keys()|V.keys()])
            if R:T.update(R)
    return T
def run(S,n,t0):
    F=[];hit=[];C=co.Counter()
    for g,i,j in groups(S):
        if time.monotonic()-t0>125:break
        S0=S.copy();S1=S.copy()
        S0[i],S0[j]=flip(S[i],S[j],g,Q(0));S1[i],S1[j]=flip(S[i],S[j],g,Q(1))
        for h in range(3):
            if h==g:continue
            G,L=hgroup(S0,S1,h)
            deg,E,nr,pol=detect_generic(S0,S1,h,G)
            C[f'degree{deg}']+=1
            if nr:C['nonrational_minor_only']+=1
            K=critical_contacts(S0,S1,h,L)
            roots0={v for v,k in E}
            C['actual_generic_drop_before_contacts']+=len(roots0)
            for t in (K|roots0)-{Q(0)}:
                W=S.copy();W[i],W[j]=flip(S[i],S[j],g,t)
                if not all(all(z for z in G0)for G0 in W):C['zero_factor']+=1;continue
                _,J,V=envelope(W,h);A,B=dependencies(V)
                C['exact_full_grid_replay']+=1
                if B:
                    D=dict(seed=n,prep=[g,i,j,str(t)],held=h,rank=len(A),columns=len(J),minor=pol,
                           relations=[[[*J[k],str(c)]for k,c in b.items()]for b in B])
                    hit.append(D);print('full-grid drop',D,flush=True)
            F.append(dict(prep=[g,i,j],held=h,dimension=deg,poly=pol,contact=[str(z)for z in sorted(K)]))
    print(n,dict(C),'pencils',len(F),'actual hits',len(hit),flush=True)
    return dict(seed=n,stats=C,pencils=F,hit=hit)
def main():
 t0=time.monotonic();rec=[]
 for n in (25,24,23,17,16,13):
    p=f'FMM-A1440-external-operand-coverage-{n}.json' if n>=23 else f'FMM-A1436-targeted-third-plus-coverage-{n}.json' if n>=16 else f'FMM-A1422-exact-physical-coverage-{n}.json'
    H,S=read(p)
    Z=run(S,n,t0);rec.append(Z)
    if Z['hit'] or time.monotonic()-t0>125:break
 with Path('FMM-A1448-overlapping-prep-full-grid-rank-loci-result.json').open('x')as file:json.dump(rec,file,indent=2)
if __name__=='__main__':main()
