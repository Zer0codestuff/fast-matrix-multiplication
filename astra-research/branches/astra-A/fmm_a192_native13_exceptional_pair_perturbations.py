"""Close the sole A191 exceptional pair by all 512 rank-one slice perturbations over F2."""
from fmm_a191_helper_transversal_barrier import *

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('anchors',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));A=json.loads(a.anchors.read_bytes())['native_anchors'];L=[pivots([T[i][k] for i in A]) for k in range(3)];D=list(map(len,L));assert D==[8,8,11]
 H=[{} for _ in range(3)]
 for i in A:
    for k in range(3):incl(H[k],vbits(T[i][k]))
 U,V=[tuple(vbits(w) for w in T[i]) for i in (83,145)]
 # 2 independent B quotient directions and independent A-C product columns; A leak is common, C is internal.
 assert rank([normal(H[1],U[1]),normal(H[1],V[1])])==2 and normal(H[0],U[0])==normal(H[0],V[0])!=0
 assert not normal(H[2],U[2]) and not normal(H[2],V[2]) and pair(U[0],U[2],63)!=pair(V[0],V[2],63)
 delta=vbits(T[83][0],L[0])^vbits(T[145][0],L[0]);D0=[pair(delta,b,8) for b in range(256)];assert delta
 M=[0]*11
 for i in A:
    for x,y,z in product(*[[j for j,t in enumerate(P) if T[i][k][t]&1] for k,P in enumerate(L)]):M[z]^=1<<(8*x+y)
 O=[]
 for j in (83,145):
    c=vbits(T[j][2],L[2]);pivot=(c&-c).bit_length()-1;E={}
    for h,w in enumerate(M):
       if h!=pivot:incl(E,w^(M[pivot] if c>>h&1 else 0))
    assert len(E)==10
    C={};H0=defaultdict(list)
    for u,v in product(range(1,256),repeat=2):
       w=pair(u,v,8);x=normal(E,w);H0[x].append(w)
       if x==0:incl(C,w)
    assert len(C)==8
    G={}
    for q,R in H0.items():
       if not q:continue
       B={}
       for w in R:incl(B,normal(C,w))
       G[q]=list(B.values())
    high=sorted(q for q,r in G.items() if len(r)>=2);assert len(high)==16 and max(map(len,G.values()))==2
    beta={normal(E,M[pivot]^m):b for b,m in enumerate(D0)};assert len(beta)==256 and 0 not in beta
    R=Counter();Y=Counter();W0=[]
    for t,b in sorted(beta.items()):
       V=G.get(t,[]);assert len(V)<=1;Y[len(V)]+=1
       # A twelve-dimensional extension needs four added dimensions beyond C. Without at least one rank-2
       # quotient line beside t, the three line fibers have total dimension at most three.
       preds=0;ok=0;mx=0
       for q in high:
          h=q^t;W=G.get(h,[])
          if len(V)+len(W)+len(G[q])<4:continue
          r=rank(V+W+G[q]);preds+=1;R[r]+=1;mx=max(mx,r)
          if r>=4:ok+=1
       if ok:W0.append(b)
    O.append(dict(helper=j,W_projection=hex(c),A_delta_projection=hex(delta),common_contraction_dim=10,
       fixed_rankone_count=len(H0[0]),fixed_rankone_span=8,quotient_rankone_line_histogram=Counter(map(len,G.values())),
       all_perturbations_tested=len(beta),target_line_rank_histogram=Y,rank_at_least_four_survivors=W0,
       candidate_plane_actual_extension_rank_histogram=R))
 with a.out.open('x') as q:json.dump(dict(native=a.native.name,pair=[83,145],results=O,
    pair_binary_rank_15_certified=all(not r['rank_at_least_four_survivors'] for r in O),
    scope='For both ways of killing one helper A-quotient lift, test all B0 perturbations. An arbitrary rank <=14 pair replacement would yield a rank <=12 such tensor after killing two summands in B.'),q,indent=2);q.write('\n')
 print(O,flush=True)
if __name__=='__main__':main()
