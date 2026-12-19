"""Sparsify chart bases while provably preserving each full Ferrers mask subspace."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import json,sys,time
from sympy import Matrix,eye
from exact_dual_flag_packing import pack
HERE=Path(__file__).resolve().parent

def chains(n,m,Q,rows):
    n0=n if rows else m;n1=m if rows else n
    C=[set()for _ in range(n1)]
    for i,j in Q:C[j if rows else i].add(i if rows else j)
    W=sorted(set(map(frozenset,C)),key=lambda t:(len(t),tuple(sorted(t))))
    assert all(a<=b for a,b in zip(W,W[1:])),W
    return [sorted(a)for a in W if a and len(a)<n0]

def gauge_stats(G):
    H=G.inv();N=lambda W:sum(bool(v)for v in W);U=lambda W:sum(v not in (0,-1,1)for v in W)
    return dict(nnz=N(G),inverse_nnz=N(H),total=N(G)+N(H),nonunit=U(G)+U(H),max_support=max(sum(bool(x)for x in r)for W in (G,H)for r in W.tolist()))

def replay_masks(I,J,M):
 H=[a.inv()*b for a,b in zip(I,J,strict=True)];A=[B.T for B in H];B=[G.inv()for G in H];checks=0
 for k,Z in enumerate(M):
    t=(k+1)%3;L=[tuple(j for j,a in enumerate(A[k][:,i])if a)for i in range(A[k].cols)];R=[tuple(i for i,a in enumerate(B[t][:,j])if a)for j in range(B[t].cols)]
    for i,j in Z:
        C=set(product(L[i],R[j]));assert C<=Z,(k,i,j,C-Z);checks+=len(C)
 return checks

def run(cert):
 t0=time.monotonic();f=Path(cert);J=json.loads(f.read_text());S=tuple(J['shape']);Akeys=['short_basis_G0','inner_basis_G1','long_basis_G2'];G=[Matrix(J[t])if t in J else eye(S[i])for i,t in enumerate(Akeys)];M=[set(divmod(x,S[(i+1)%3])for x in J.get(k+'_holes',[]))for i,k in enumerate('ABC')]
 options=[];audit=[]
 for k,n in enumerate(S):
    r=(k+1)%3;l=(k+2)%3;L=chains(n,S[r],M[k],True);R=chains(S[l],n,M[l],False)
    # Matrix entries are rational string in source certificates. SymPy parsing
    # of unit/integer/rational literal is validated by Matrix itself.
    raw=G[k];left=raw.inv().T;cv=[tuple(tuple(left[:,j])for j in q)for q in L];vr=[tuple(tuple(raw[:,j])for j in q)for q in R]
    O=[];U=[]
    for mode,c in [('original',raw),('prefer_literal_units',None),('simple_intersections',None)]:
        if c is None:
            c,D=pack(n,vr,R,cv,L,prefer_units=mode=='prefer_literal_units');assert c is not None
        else:D=None
        Z=gauge_stats(c);U.append(dict(mode=mode,stats=Z,compatibility=D));O.append((mode,c,Z))
    options.append(O);audit.append(dict(axis=k,incoming_vectors=R,outgoing_covectors=L,choices=U))
 variants=[];stems=set()
 # Keep all combinations whose sparse proxy improves at least one axis
 # without worsening total work substantially. There are at most 27.
 for q in product(*options):
    score=sum(c[2]['total'] for c in q);scalar=sum(c[2]['nonunit']for c in q);tag=''.join('o'if v[0]=='original'else'u'if v[0]=='prefer_literal_units'else's'for v in q)
    prefer=tuple(c[1] for c in q);H=tuple(tuple(c)for c in prefer)
    if H in stems:continue
    stems.add(H)
    checked=replay_masks(G,prefer,M);variants.append((score,scalar,tag,checked,prefer))
 variants.sort(key=lambda c:(c[0]+c[1],c[2]));res=[]
 for a,b,c,g,H in variants[:6]:
    dst=f.with_name(f.name.removesuffix('-certificate.json')+f'-flag-{c}-certificate.json');K=dict(J,mask_subspace_exact_checks=g,mask_stabilizer_base=f.name)
    for k,j in zip(Akeys,H,strict=True):K[k]=[[str(v)for v in r]for r in j.tolist()]
    dst.write_text(json.dumps(K,indent=2)+'\n');res.append(dict(label=c,gauge_support=a,nonunit=b,proof=g,certificate=dst.name))
 W=dict(source=f.name,shape=S,axes=audit,variants=res,total_compatible=len(variants),seconds=time.monotonic()-t0,scope='the simultaneous flag compatibility is exact; every changed basis verified on all masked coordinate dyads; chosen by support proxy before arithmetic compilation')
 f.with_name(f.name.removesuffix('-certificate.json')+'-flag-stabilizer-scout.json').write_text(json.dumps(W,indent=2)+'\n');print({k:v if k!='axes'else [(x['axis'],[(o['mode'],o['stats'])for o in x['choices']])for x in v]for k,v in W.items()},flush=True)
if __name__=='__main__':run(sys.argv[1])
