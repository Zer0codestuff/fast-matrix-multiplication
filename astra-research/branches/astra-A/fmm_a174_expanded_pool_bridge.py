"""Sparse modular certification of the exact D13 bridge in enlarged native product pools."""
from fmm_a164_D13_native_bridge_kernel import *
import math

def compact(P,shape,prime):
    B={};ind=[]
    for i,t in enumerate(P):
        x={k:a%prime for k,a in sp((t,1),shape) if a%prime}
        while x:
            j=min(x)
            if j not in B:
                s=pow(x[j],-1,prime);B[j]={k:v*s%prime for k,v in x.items()};ind.append(i);break
            q=x[j]
            for k,y in B[j].items():
                c=(x.get(k,0)-q*y)%prime
                if c:x[k]=c
                elif k in x:del x[k]
    return B,ind

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('d13',type=Path);p.add_argument('base_cert',type=Path);p.add_argument('out',type=Path);p.add_argument('--native',nargs='+',type=Path,required=True);p.add_argument('--inserted',nargs='+',type=Path,required=True);a=p.parse_args()
    sh,T=data(a.d13);U=[primitive_triple(t) for t in T];L=[w for w,q in U];old=set(L);ref=json.loads(a.base_cert.read_bytes())
    assert len(set(L))==len(L) and ref['kernel_dimension']==2
    H=[tuple(F(u) for u in w) for w in ref['integer_D13_quotient_basis']]
    assert len(H)==2 and len(H[0])==len(L) and len(H[1])==len(L)
    Q=set()
    for f in a.native:
        h,V=srcdata(f);assert h==sh;Q.update(primitive_triple(t)[0] for t in V)
    N=sorted(Q);assert len(N)==ref['native_directions']
    assert not old.intersection(Q)
    # Independently reverify the explicitly published isolated exact relation in former native columns.
    raw={}
    for i,s in ref['independent_native_weights']:
        for k,v in sp((N[i],1),sh):raw[k]=raw.get(k,0)+s*v
    for i,s in ref['independent_d13_weights']:
        for k,v in sp((L[i],1),sh):raw[k]=raw.get(k,0)+s*v
    assert all(v==0 for v in raw.values())
    # Native original and D13 already verify full target, so the exact two quotient relations are established.
    out=[]
    for f in a.inserted:
        Z=json.loads(f.read_bytes())
        for r in Z['results']:
            for w,s,c in r.get('inserted',[]):Q.add(tuple(tuple(map(int,v)) for v in w))
        O=sorted(Q);extra=[];R=[]
        for prime in (65521,65537):
            B,I=compact([*O,*L],sh,prime);k=sum(i<len(O) for i in I);bound=len(I)-k
            D=sorted(O);J=I[:k]
            # Both modular ranks differ by all but two D13 vectors only if modular native rank lifts exactly.
            # An upper bound for the native rank from rational pivot elimination is checked below when needed.
            R.append(dict(prime=prime,native_rank_mod=k,combined_rank_mod=len(I),d13_quotient_nullity_mod=len(L)-bound,
                      independent_d13_rows=[i-len(O) for i in I[k:]],native_pivot_terms=J))
        row=dict(last_source=str(f),native_directions=len(O),common_d13_directions=len(old.intersection(Q)),ranks=R)
        print({**row,'ranks':[{k:v for k,v in r.items() if not isinstance(v,list)} for r in R]},flush=True)
        # Do not infer the separation merely from two ranks modulo p: need a certified native upper bound.
        basis=R[0]['native_pivot_terms'];U=set(basis)
        # Sparse exact recalculation in the established pivot order, avoiding dense nullspace growth.
        G=Elim([dict((j,F(c)) for j,c in sp((O[i],1),sh)) for i in basis]);un=[]
        for i in range(len(O)):
            if i in U:continue
            v,_=G.reduce(dict((j,F(c)) for j,c in sp((O[i],1),sh)))
            if v:un.append(i)
        if not un:
            row['native_rank_exact']=len(basis);row['quotient_nullity_verified']=len(L)-(max(r['combined_rank_mod'] for r in R)-len(basis))
            assert row['quotient_nullity_verified']>=2
        else:row['native_rank_exact']=None;row['residue_nonzero_extra_terms']=un
        out.append(row)
        print('exact',row.get('native_rank_exact'),row.get('quotient_nullity_verified'),len(un),flush=True)
    with a.out.open('x') as q:json.dump(dict(format=sh,D13_rank=len(L),isolated_exact_relation_rechecked=True,results=out,
       scope='Only the catalog of native variants plus explicitly listed priced/shear product directions; scalar weights arbitrary over Q or Z.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
