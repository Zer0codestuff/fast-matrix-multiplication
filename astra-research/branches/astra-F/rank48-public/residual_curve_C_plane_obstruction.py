#!/usr/bin/env python3
"""Check exact C subspaces along rational curves and every known exact joint Taylor coefficient."""
from residual_curve_group_composition import *
from residual_eight_cube import integral_coords
from residual_structure import rank,slices,choose_comb
from collections import Counter
def pcoeff(f,k):return f[k] if k<len(f) else F(0)
def main(name):
    D0,T,V=load(name)
    CP=[None]*16
    normalized=[None]*4
    babs=[]
    for g,I in enumerate(GROUPS):
        crows=[T[i][2] for i in I]
        P,_=elim([{j:x for j,x in enumerate(f) if x} for f in crows],keep=True);assert len(P)==4
        for i in I:CP[i]=P
        r,U,E=integral_coords(crows);assert r==4
        B=[sum((u[k]&1)<<j for j,u in enumerate(E)) for k in range(4)]
        babs.append(B)
        for mask in (32,128):
            assert all((mask&b).bit_count()%2==0 for b in B)
    S=slices([x%2 for x in D0['residual']],2)
    mm={x:rank(choose_comb(S,x)) for x in (32,128,160)}
    assert list(mm.values())==[4]*3
    for v in BY_GROUP:
        path=D/(name+'_residual_verified_rational_curve_'+v+'.json')
        A=json.loads(path.read_text());C=[(list(map(F,a)),list(map(F,b))) for a,b in A['pade']]
        Z=normalize_data(C)
        for i,row in enumerate(Z):
            U=row[2][0]
            for k in range(max(map(len,U))):
                assert not push({j:pcoeff(w,k) for j,w in enumerate(U) if pcoeff(w,k)},CP[i])[0]
        print('curve',v,'all C polynomials stay in their assigned rational subspaces',flush=True)
    F0=json.loads((D/(name+'_residual_formal_chart.json')).read_text())['chart']
    n=Counter();fail=Counter();examples=[];degree2={}
    for u,(V,l) in F0.items():
        d=sum(map(int,u.split(',')));n[d]+=1
        if d==2:degree2[u]=[]
        for i in range(16):
            v={j:F(V[str(q)],l) for j in range(8) if (q:=24*i+16+j) and str(q) in V}
            rem,_=push(v,CP[i])
            if rem:
                fail[d]+=1
                if d==2:degree2[u].append(i)
                if len(examples)<5:examples.append((u,i,{j:str(x) for j,x in rem.items()}))
    print('formal C-containment Taylor monomials by order',n,'noncontained term/coefficient pairs',fail,'examples',examples,flush=True)
    out={'term_groups':GROUPS,'saturated_integer_C_subspaces_mod2_bases':babs,'common_annihilators_binary':list(mm),'slice_ranks':mm,
      'all_exact_curves_contained':True,'exact_formal_monomials_by_order':n,'exact_formal_failures_by_order':fail,'examples':examples,'quadratic_escape_indices':degree2}
    (D/(name+'_residual_joint_C_subspace_obstruction.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
