"""Sequential two-mode elimination with quantified first projection, then a transverse kill."""
from fmm_a191_helper_transversal_barrier import *
from itertools import permutations

def xor(values):
    z=0
    for x in values:z^=x
    return z

def soluble(eqs):
    B={}
    for mask,rhs in eqs:
        while mask:
            h=(mask&-mask).bit_length()-1
            if h not in B:B[h]=(mask,rhs);break
            m,t=B[h];mask^=m;rhs^=t
        else:
            if rhs:return False
    return True

def main():
 p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('tris',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.native.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));F=json.loads(a.tris.read_bytes());A=F['native_anchors'];L=[{} for _ in range(3)];D=[len(w) for w in T[0]]
 S=[tuple(vbits(w) for w in x) for x in T]
 for i in A:
    for k in range(3):incl(L[k],S[i][k])
 out=[]
 for U in F['undetermined_cases']:
    J=U['helpers'];W=[S[i] for i in J];Q=[tuple(normal(L[k],t[k]) for k in range(3)) for t in W];stats=[]
    for k,l,m in permutations(range(3)):
        r0=rank(w[k] for w in Q);r1=rank(w[l] for w in Q)
        if r0+r1<3 or rank(w[m] for w in Q)!=rank(w[m] for w in W):continue
        pp=(k+1)%3;qq=(k+2)%3
        assert rank(pair(w[pp],w[qq],D[qq]) for w in W)==3
        # Any first-mode projection eliminating r0 summands fixes the original factor span.
        # Therefore the new helper vectors obey every linear relation in the original quotient.
        base=[]
        for b in range(1,8):
            v=xor(Q[i][k] for i in range(3) if b>>i&1)
            if not v:base.append((b,xor(W[i][k] for i in range(3) if b>>i&1)))
        want=3-r0;bad=[];S0=[]
        if want==1:
            # Rank zero is equivalently all actual external-mode by final-mode coordinate equations zero.
            mask=[sum((((Q[i][l]>>j)&1)&((W[i][m]>>h)&1))<<i for i in range(3)) for j in range(D[l]) for h in range(D[m])]
            S0=[sorted(set(b for b in mask if b))]
        else:
            assert want==2 and r1==2
            # Rank <=1 iff one of the three nonzero linear functionals on the external 2D span kills all columns.
            P=pivots([[w[l]>>j&1 for j in range(D[l])] for w in Q]);assert len(P)==2
            for u in range(1,4):
                b0=[sum(((t[l]>>j)&1)<<i for i,j in enumerate(P)) for t in Q]
                F0=[(w&u).bit_count()%2 for w in b0]
                V0=[sum((F0[i]&((W[i][m]>>j)&1))<<i for i in range(3)) for j in range(D[m])]
                S0.append(sorted(set(b for b in V0 if b)))
        for s,B in enumerate(S0):
            if all(soluble([(i,0) for i in B]+[(i,(v>>j)&1) for i,v in base]) for j in range(D[k])):bad.append(s)
        stats.append(dict(order=[k,l,m],initial_eliminated=r0,second_required=want,all_bad_rank_systems=len(S0),feasible_bad_systems=bad,soluble=bool(bad),
              first_relation_masks=[m for m,v in base],first_relations_rhs=list(map(hex,[v for m,v in base])),second_equation_sets=S0))
    out.append(dict(helpers=J,certified=any(not h['soluble'] for h in stats),branches=stats))
 with a.out.open('x') as q:json.dump(dict(native_anchors=A,results=out,
    scope='All first projections in the indicated modes allowed; linear feasibility proves or refutes whether fewer than three elimination directions can remain before a final transverse projection annihilates helpers.'),q,indent=2);q.write('\n')
 print([(r['helpers'],r['certified'],[(q['order'],q['soluble']) for q in r['branches']]) for r in out],flush=True)
if __name__=='__main__':main()
