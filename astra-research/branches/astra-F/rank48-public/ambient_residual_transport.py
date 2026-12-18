#!/usr/bin/env python3
"""Find exact ambient GL(4,F2)^3 transport from the 201 cube to canonical."""
from ambient_residual_symmetry import *
def graph(E):
    S={mix(E,v) for v in range(256)}
    L={(a,b) for a,b in itertools.product(range(1,16),repeat=2) if sum(b<<(4*j) for j in bits(a)) in S}
    assert len(L)==6
    return dict(L)
def transport_mode(Es,Et,G,I):
    fs=graph(Es);ft=graph(Et);left=set(fs);right=set(ft.keys())
    invL={b:a for a,b in fs.items()};singles=[]
    for b in sorted(invL):
        if rank(singles+[b])>len(singles):singles.append(b)
    assert len(singles)==3
    L=system(Et);r=defaultdict(list)
    for Q in G:r[tuple(mix(Q,b) for b in singles)].append(Q)
    M={}
    for P in G:
        if {mix(P,a) for a in left}!=right:continue
        targets=tuple(ft[mix(P,invL[b])] for b in singles)
        for Q0 in r[targets]:
            if not all(mix(Q0,b)==ft[mix(P,a)] for a,b in fs.items()):continue
            Q=inv(transp(Q0));C=[solve(L,wordmap(X,P,Q)) for X in Es]
            if None in C:continue
            assert rank(C)==8
            M.setdefault(I[P],{})[I[Q]]=tuple(C)
    return M
def core(nm):
    X=json.loads((D/(nm+'_core_boundary.json')).read_text())['core_terms']
    return [tuple(sum((v&1)<<j for j,v in enumerate(f)) for f in t) for t in X]
if __name__=='__main__':
    G=maps4();I={v:i for i,v in enumerate(G)}
    names=['4x4x4_48_201','4x4x4_48_canonical']
    X,Y=[json.loads((D/(nm+'_residual_8cube.json')).read_text()) for nm in names];S,T=[[x&1 for x in D0['residual']] for D0 in (X,Y)]
    E=[[colBasis(V) for V in D0['ambient_integer_embeddings']] for D0 in (X,Y)]
    M=[transport_mode(a,b,G,I) for a,b in zip(*E)]
    CA,CB=map(core,names);CBp={(a,b) for a,b,c in CB};CBq=set(CB)
    valid=[];possible=[sum(map(len,m.values())) for m in M]
    for j,L in M[0].items():
        for k,U in L.items():
            for h,V in M[1].get(k,{}).items():
                W=M[2].get(h,{}).get(j)
                if W is None or change(change(change(S,U,0),V,1),W,2)!=T:continue
                pairs_ok=False;terms_ok=False
                if U[0]>>2==U[1]>>2==V[0]>>2==V[1]>>2==0:
                    implied={((mix(U,a<<2)>>2),(mix(V,b<<2)>>2),mix(W,c)) for a,b,c in CA}
                    pairs_ok={(a,b) for a,b,c in implied}==CBp
                    terms_ok=implied==CBq
                valid.append({'ambient':[G[j],G[k],G[h]],'induced':[U,V,W],'matches_projected_AB_pairs':pairs_ok,'matches_projected_ABC_terms':terms_ok})
    out={'pair_counts_m0_m1_m2':possible,'number_residual_transports':len(valid),'number_preserving_AB_core_pairs':sum(x['matches_projected_AB_pairs'] for x in valid),'number_preserving_ABC_core_terms':sum(x['matches_projected_ABC_terms'] for x in valid),'transports':valid}
    print({k:v for k,v in out.items() if k!='transports'},flush=True)
    (D/'201_to_canonical_ambient_binary_transports.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
