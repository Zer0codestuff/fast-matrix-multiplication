"""Finite quotient prefilter for many disjoint cross-axis flips after arbitrarily many first-axis rebases."""
from fmm_a271_two_axis_rebase_then_flip import *
import math

def modv(x,p):return x.numerator*pow(x.denominator,-1,p)%p

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('contacts',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.seed.read_bytes());T=[Z[s] for s in 'uvw'];U=json.loads(a.contacts.read_bytes());R=len(T[0]);Q=[]
 for W0 in U['modes']:
    k='uvw'.index(W0['fixed_first']);i='uvw'.index(W0['fixed_second']);j=3-k-i;G,sg=group(T,k);I={tuple(v):i for i,v in enumerate(G)};W=[cast([sg[v[0]]*a for a in T[k][v[0]]]) for v in G];A=[[cast([sg[l]*v for v in T[i][l]]) for l in B] for B in G];B=[[cast(T[j][l]) for l in g] for g in G]
    C=[None]*R
    for g,L in enumerate(G):
        for k0,r in enumerate(L):C[r]=tensor(W[g],B[g][k0])
    K=Elim(C);M=[];channels=[];flat=[];P=65521;H=[];stats=Counter()
    for X0 in W0['crosses']:
       g,h=[I[tuple(q)] for q in X0['groups']];m=len(G[g]);n=len(G[h]);_,J=null_columns([{q:v for q,v in enumerate(b) if v} for b in A[g]+A[h]])
       X=[coeff(q,m+n)[:m] for q in J];Y=[[-v for v in coeff(q,m+n)[m:]] for q in J];assert all(mul(A[g],x)==mul(A[h],y) for x,y in zip(X,Y))
       off=len(flat);E=[];F0=[]
       for z in B[g]:
           q,c=K.reduce(tensor(W[h],z),trace=True);E.append(q);F0.append({r:-t for r,t in c.items()})
       flat.extend(E);assert len(null_columns(E)[0])==m
       channels.append(dict(gh=(g,h),slots=(G[g],G[h]),X=X,Y=Y,Q=E,coord=F0,indices=list(range(off,off+m))))
       M.extend([len(channels)-1]*len(E));H.append([{q:modv(t,P) for q,t in v.items()} for v in E]);assert len(null_columns(H[-1],P)[0])==m
    _,null=null_columns(flat);stats['quotient_nullity_all']=len(null);stats['quotient_columns']=len(flat)
    Q0=[set() for _ in channels]
    # Any chain using one cross per channel can only involve channels in dependency circuits.
    for h in null:
       V={M[q] for q in h}
       for q in V:Q0[q].update(V)
    stats['channels_in_any_quotient_circuit']=sum(bool(z) for z in Q0)
    for (a0,d),(a1,e) in combinations(enumerate(channels),2):
        if set(d['gh'])&set(e['gh']):continue
        stats['disjoint_channel_pairs']+=1
        if len(null_columns(H[a0]+H[a1],P)[0])==len(H[a0])+len(H[a1]):continue
        _,N=null_columns(d['Q']+e['Q'])
        if not N:continue
        stats['exact_quotient_overlap']+=1
        m=len(d['Q']);n=len(e['Q']);U=[coeff(q,m+n)[:m] for q in N];V=[[-t for t in coeff(q,m+n)[m:]] for q in N]
        vec=[]
        for y,z in zip(U,V):
           alpha=[sum(t*q.get(r,0) for t,q in zip(y,d['coord']))-sum(t*q.get(r,0) for t,q in zip(z,e['coord'])) for r in range(R)];vec.append(alpha)
        has=[]
        for t,J in [(d,U),(e,V)]:
            X,Y=t['X'],t['Y'];i0,i1=t['slots'];b=any(dot(x,y) for x,y in product(X,J));w=any(dot(x,[v[r] for r in i0])-dot(z,[v[r] for r in i1]) for (x,z),v in product(zip(X,Y),vec));has.extend([b,w])
        stats['all_slopes_nonzero_pairs']+=int(all(has))
        if len(Q)<100:print(dict(axis=W0['fixed_first']+W0['fixed_second'],pair=[d['slots'],e['slots']],intersect_dim=len(N),test=has),flush=True)
        M.append(-1) if False else None
        if all(has):
            # Persist an exact raw positive candidate for independent construction.
            fn=a.out.with_name(a.out.stem+'-positive-'+W0['fixed_first']+W0['fixed_second']+f'-{a0}-{a1}.json')
            def mat(v):return [[str(t) for t in x] for x in v]
            with fn.open('x') as q:json.dump(dict(source=str(a.seed),axes=[k,i,j],gauge='fixed-axis first nonzero positive, sign moved to second common-factor axis',slots=[d['slots'],e['slots']],X=[mat(d['X']),mat(e['X'])],Y=[mat(d['Y']),mat(e['Y'])],y_quotient_choices=[mat(U),mat(V)],old_basis_dyad_difference=mat(vec)),q,indent=2)
    stats['contact_channels']=len(channels)
    Q.append(dict(axis=W0['fixed_first']+W0['fixed_second'],counts=stats,global_quotient_nullspace=[[[M[r],r,str(t)] for r,t in sorted(z.items())] for z in null],channel_slots=[t['slots'] for t in channels],channel_column_maps=[t['indices'] for t in channels]));print(dict(axis=Q[-1]['axis'],**stats),flush=True)
 with a.out.open('x') as f:json.dump(dict(source=str(a.seed),contacts=str(a.contacts),orientations=Q,scope='Cross-dyad quotient dependencies for any set of disjoint-group flips holding the same second axis fixed. Two-column support and valid pairing/determinant slopes tested exactly. Other mixed flips are not included.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
