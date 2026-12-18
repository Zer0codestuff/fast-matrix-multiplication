"""All two-/three-factor span representations of the nonternary outlier, exact."""
from fmm_a166_native314_fast_integer_triple import *

def mat0(v):return {j:F(w) for j,w in enumerate(v) if w}
def arith(v,p):return {j:int(w)%p for j,w in enumerate(v) if int(w)%p}
def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();sh,T=data(a.seed);A=[primitive_triple(t)[0] for t in T];O=[i for i,t in enumerate(T) if any(abs(x)>1 for v in t for x in v)];assert len(O)==1;o=O[0];prime=65521;H=[];rng=Random(17033)
 for k in range(3):
    z=A[o][k];R=defaultdict(list)
    for i,w in enumerate(A):
        if i!=o:R[w[k]].append(i)
    assert z not in R
    L=sorted(R);C=Elim([arith(z,prime)],prime);V=[C.reduce(arith(t,prime))[0] for t in L];G=defaultdict(list)
    for i,w in enumerate(V):G[modc(w,prime)].append(i)
    assert None not in G
    Gq=Elim([mat0(z)]);qrels=0
    for w in G.values():
        x=Gq.reduce(mat0(L[w[0]]))[0]
        for i in w[1:]:
            v=Gq.reduce(mat0(L[i]))[0];assert qc(x)==qc(v);qrels+=1
    K=list(G.values());Y=[V[t[0]] for t in K];f=len(z)
    for j in range(8):
        Z=[[rng.randrange(prime) for i in range(f)] for k0 in range(3)];P=[tuple(sum(a[i]*v for i,v in w.items())%prime for a in Z) for w in Y]
        if all(any(v) for v in P) and len({modc({i:y for i,y in enumerate(u) if y},prime) for u in P})==len(P):break
    else:raise ValueError('no faithful projective projection')
    s=f'{len(P)} {prime}\n'+'\n'.join(' '.join(map(str,v)) for v in P)+'\n';Q=subprocess.run(['./tmp/a165_linehash'],input=s,text=True,capture_output=True,check=True).stdout.splitlines()
    q2=[x for J in K for x in combinations(J,2)];q3=set()
    for ln in Q:
        I=list(map(int,ln.split()));
        for J in combinations(I,3):
            v=triple([Y[j] for j in J],prime)
            if v and all(v):
                for x in product(*(K[j] for j in J)):q3.add(tuple(sorted(x)))
    best=[];fail=0;sing=[]
    for I in q2+sorted(q3):
        try:B=Elim([mat0(L[i]) for i in I])
        except ValueError:sing.append(I);continue
        q,x=B.reduce(mat0(z),trace=True)
        if q:continue
        v=[-x.get(i,0) for i in range(len(I))]
        if not all(v):continue
        s=tuple(sum(w*L[i][j] for i,w in zip(I,v)) for j in range(len(z)));assert s==z
        best.append(dict(factor_groups=[R[L[i]] for i in I],weights=list(map(str,v))))
    H.append(dict(mode=k,directions=len(L),modular_quotient_classes=len(K),all_pair_candidates=len(q2),all_distinct_class_triple_candidates=len(q3),
              exact_target_span=best,exact_quotient_gauge_comparisons=qrels,rank_deficient_full_tuples=len(sing)))
    print(dict(mode=k,pairs=len(q2),triples=len(q3),exact_spans=len(best)),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),outlier=o,results=H,
   scope='All exact minimal two-/three-helper linear spans in each separate factor axis. Dedup identical primitive factor directions, then modular rank-two circuits in the full quotient; minimal triple cannot include an exact pair quotient collision.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
