"""Independent original-row packing and minimum binary support for the one A175 active packet."""
from fmm_a175_native_parity_matroid import *
import z3

def cols(T,sh):
    R=defaultdict(int)
    for i,w in enumerate(T):
        for k,c in sp((w,1),sh):
            if c&1:R[k]|=1<<i
    return R

def build(A,n,cap):
    from itertools import combinations
    G=set(A);M={w: (w&n) for w in G};C=set(w for w,v in M.items() if v.bit_count()==1);E={w for w in G if not w&n};
    # Permit XOR between two rows giving target label and small support.
    D=defaultdict(list)
    for v in G:D[M[v]].append(v)
    for u in G:
        q=M[u]
        for i in indices(n):
            for v in D.get(q^(1<<i),[]):
                w=u^v
                if w.bit_count()<=cap:C.add(w)
    small=defaultdict(set)
    for v in sorted(E,key=int.bit_count)[:340]:
        for i in indices(v):small[i].add(v)
    for u in sorted(C,key=int.bit_count)[:1400]:
        H=set().union(*(small[i] for i in indices(u)))
        for v in H:
            if (u^v).bit_count()<=min(cap,u.bit_count()+1):C.add(u^v)
    D=defaultdict(list)
    for u in C:D[u&n].append(u)
    out={}
    for k,W in D.items():
        S=[]
        for u in sorted(W,key=lambda z:(z.bit_count(),z)):
            if not any((s&u)==s for s in S):S.append(u)
        out[k]=S
    return out

def packing(D,seconds):
    s=z3.Solver();s.set(timeout=seconds*1000);rows=defaultdict(list);atoms=[]
    for q,S in sorted(D.items()):
        H=[]
        for V in S:
            g=z3.Bool('c'+str(len(atoms)));atoms.append((g,V));H.append(g)
            for i in indices(V):rows[i].append(g)
        if not H:return 'empty',None
        s.add(z3.PbEq([(g,1) for g in H],1))
    for i,S in rows.items():
        if len(S)>1:s.add(z3.PbLe([(v,1) for v in S],1))
    r=s.check()
    return str(r),[V for g,V in atoms if z3.is_true(s.model().eval(g,model_completion=True))] if r==z3.sat else None

def xor(V):
    if not V:return z3.BoolVal(False)
    if len(V)==1:return V[0]
    h=len(V)//2;return z3.Xor(xor(V[:h]),xor(V[h:]))

def equations(R,n,B,max_cap,seconds):
    s=z3.Solver();s.set(timeout=seconds*1000);X=[z3.Bool('x'+str(i)) for i in range(n)];
    H={}
    for Y in sorted(set(R.values()),key=lambda z:(z.bit_count(),z)):
        U=Y
        while U:
            k=(U&-U).bit_length()-1
            if k not in H:H[k]=U;break
            U^=H[k]
    # All actual original rows retained; the echelon check adds alternate exact consequences.
    for Y in sorted(set(R.values())|set(H.values()),key=lambda z:(z.bit_count(),z)):
        e=xor([X[j] for j in indices(Y)]);b=(Y&B).bit_count()%2;s.add(e if b else z3.Not(e))
    s.add(z3.PbLe([(x,1) for x in X],max_cap))
    ans=s.check();sol=None
    if ans==z3.sat:
        M=s.model();sol=sum(1<<j for j,x in enumerate(X) if z3.is_true(M.eval(x,model_completion=True)))
        assert sol.bit_count()<=max_cap and all(((u&B).bit_count()^(u&sol).bit_count())%2==0 for u in R.values())
    return str(ans),sol,len(H)

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('matroid',type=Path);p.add_argument('output',type=Path);p.add_argument('--seconds',type=int,default=10);a=p.parse_args();Z=json.loads(a.matroid.read_bytes());T=Z['column_directions'];S=[];cache={}
    for W in Z['binary_matroid_components']:
        H=[s for s in W['components'] if s['exact_minimum'] is None];assert len(H)==1
        K=H[0];I=K['directions'];x=sum(1<<j for j,i in enumerate(I) if i in K['anchor']);R=cols([T[i] for i in I],Z['format']);O=set(R.values());
        assert all(((sum(1<<j for j,i in enumerate(I) if i in w)&v).bit_count()%2)==0 for w in K['basis'] for v in O)
        sig=(tuple(I),x)
        if sig in cache:Q=dict(cache[sig]);Q['last_source']=W['last_source'];S.append(Q);continue
        D=build(O,x,14);assert len(D)==x.bit_count();status,P=packing(D,a.seconds)
        K0=dict(last_source=W['last_source'],packet_columns=len(I),anchor=x.bit_count(),literal_constraint_rows=len(O),
              single_anchor_check_candidates=[len(v) for v in D.values()],packing_status=status,packed_checks=None,packet_mod2_solution=None)
        if P is not None:
            assert len(P)==x.bit_count() and len(set(y&x for y in P))==x.bit_count() and sum(y.bit_count() for y in P)==int(sum(P)).bit_count()
            # Independently express every proposed dual check in actual coefficient rows, exact bit elimination.
            Y={}
            for t,v in R.items():
                h={t}
                while v:
                    j=(v&-v).bit_length()-1
                    if j not in Y:Y[j]=(v,h);break
                    v^=Y[j][0];h^=Y[j][1]
            Q=[]
            for v in P:
                h=set();w=v
                while w:
                    j=(w&-w).bit_length()-1;w^=Y[j][0];h^=Y[j][1]
                u=0
                for k in h:u^=R[k]
                assert u==v and (u&x).bit_count()%2
                Q.append(dict(actual_row_xor=sorted(h),packet_directions=[I[k] for k in indices(v)]))
            K0.update(packed_checks=Q,certified_global_parity_lower_bound=W['parity_lower_bound']-K['raw_complement_lower_bound']+len(P))
        else:
            ans,Y,r=equations(R,len(I),x,x.bit_count()-1,a.seconds);K0.update(packet_status=ans,packet_binary_rank=r)
            if ans=='unsat':K0.update(certified_global_parity_lower_bound=W['parity_lower_bound']-K['raw_complement_lower_bound']+x.bit_count())
            if Y is not None:K0.update(packet_mod2_solution=[I[j] for j in indices(Y)])
        cache[sig]=K0;S.append(K0)
        print({k:v if not isinstance(v,list) else len(v) for k,v in K0.items()},flush=True)
    with a.output.open('x') as q:json.dump(dict(source=str(a.matroid),results=S),q,indent=2);q.write('\n')
if __name__=='__main__':main()
