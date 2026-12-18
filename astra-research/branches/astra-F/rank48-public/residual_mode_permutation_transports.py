#!/usr/bin/env python3
"""Cyclic/reversing ambient mode transports of the residual and the 32 native anchors."""
from ambient_residual_transport import *
def transp4(x):return sum(((x>>(4*i+j))&1)<<(4*j+i) for i in range(4) for j in range(4))
def parity(p):return sum(p[i]>p[j] for i,j in itertools.combinations(range(3),2))%2
def permute(T,p):
    R=[0]*512
    for i,j,k in itertools.product(range(8),repeat=3):
        q=(i,j,k);a,b,c=[q[m] for m in p]
        R[64*a+8*b+c]=T[64*i+8*j+k]
    return R
def main(name):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());T=[x%2 for x in D0['residual']]
    E=[colBasis(V) for V in D0['ambient_integer_embeddings']]
    mask=lambda a:sum((int(x)&1)<<i for i,x in enumerate(a))
    F={tuple(map(mask,t)):i for i,t in zip(D0['frozen_ids'],D0['frozen_tensor_factorization'])}
    G=maps4();I={v:i for i,v in enumerate(G)}
    K=json.loads((D/(name+'_anchor_release4_orbit_candidates.json')).read_text())['orbit_reps']
    V=[]
    for p in itertools.permutations(range(3)):
        s=parity(p)
        S=permute(T,p);E1=[[transp4(v) if s else v for v in E[i]] for i in p]
        M=[transport_mode(a,b,G,I) for a,b in zip(E1,E)]
        C=[];Y=[]
        for j,L in M[0].items():
            for k,U in L.items():
                for h,V0 in M[1].get(k,{}).items():
                    W=M[2].get(h,{}).get(j)
                    if W is None or change(change(change(S,U,0),V0,1),W,2)!=T:continue
                    Z=(G[j],G[k],G[h]);f0={}
                    for row,i in F.items():
                        b=[transp4(row[m]) if s else row[m] for m in p]
                        f0[i]=F.get(tuple(wordmap(t,Z[a],Z[(a+1)%3]) for a,t in enumerate(b)))
                    C.append({'ambient':Z,'induced':(U,V0,W)})
                    if all(v is not None for v in f0.values()):
                        Y.append({'anchor_permutation':f0,**C[-1]})
        print('permutation',p,'transpose',s,'residual transports',len(C),'preserving frozen anchors',len(Y),flush=True)
        V.append({'mode_permutation':p,'transpose_all_modes':s,'residual_transport_count':len(C),'preserve_frozen_transports':Y})
    F0=json.loads((D/(name+'_frozen_anchor_peeling_upto5.json')).read_text())
    Q=dict(zip(F0['frozen_ids'],F0['label_triples']))
    T0={tuple(A) for A in F0['checked'][3]['fully_unpeeled_subsets'] if sorted(len({Q[i][m] for i in A}) for m in range(3))==[2,3,3]}
    G0=[s['anchor_permutation'] for A in V for s in A['preserve_frozen_transports']]
    K=[]
    while T0:
        q=min(T0);O={tuple(sorted(g[x] for x in q)) for g in G0};assert O<=T0;T0-=O
        K.append((q,len(O)))
    print('release4 with mode permutation orbits',K,flush=True)
    (D/(name+'_ambient_mode_permutation_transports.json')).write_text(json.dumps({'mode_transports':V,'release4_expanded_orbits':K},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
