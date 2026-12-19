#!/usr/bin/env python3
"""Exhaust 9-or-fewer local products in the deepest ten-removal rank49 cases."""
from pair49_shrink import *
from deep_removals_types import one as canonical
from deep_n9_candidate_ambient import relative,apply_routes
from seed_removal_types import span_basis,coord

def main(n):
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[1:50]]
    J=[int(l.split()[0]) for l in (H/f'pair49_deep_removals_0_n{n}.txt').read_text().splitlines()]
    A={}
    for mask in J:
        I=list(bits(mask));assert len(I)==n
        D=[span_basis(S[i][m] for i in I) for m in range(3)]
        k,ntry=canonical(D,len(I))
        if k not in A:A[k]={'rank_type':[len(I)-(len(d).bit_length()-1) for d in k],'relations':k,'terms':coord(k,len(I)),'masks':[]}
        A[k]['masks'].append(mask)
    print('types',len(A),'masks',len(J),flush=True)
    ct=Counter();out=[];ans=[]
    for j,d in enumerate(A.values()):
        V=d['terms'];R=d['rank_type'];M=max(R)
        m=min((j for j in range(3) if R[j]==M),key=lambda j:R[(j+1)%3]+R[(j+2)%3]);t=time.monotonic();C=[]
        if M+3 < n-1:
            print("needs quota four",j,len(d["masks"]),R,flush=True)
            continue
        for mode,cs in [('deep_local_min64.run',M+2),('deep_local_fano_rankcap.run',M+3)]:
            cmd=[str(H/mode),str(m),str(R[(m+1)%3]),str(R[(m+2)%3]),str(M),str(cs),str(n),'1']
            inp=' '.join(str(x) for r in V for x in r)+chr(10)
            P0=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,check=True)
            L=P0.stdout.splitlines();assert L[-1].startswith('summary ')
            for l in L:
                if not l.startswith('NEW '):continue
                Y=list(map(int,l.split()[1:]))
                nk=Y.pop(0) if mode=='deep_local_min64.run' else cs
                X=tuple(tuple(Y[k:k+3]) for k in range(0,3*nk,3));assert all(all(x) for x in X) and len(X)==nk
                assert xor_words(rank1(*x,R) for x in X)==xor_words(rank1(*x,R) for x in V)
                C.append(X)
            (H/f'pair49_deep_n{n}_local_{j}_{cs}.log').write_text(P0.stdout)
        ans.append({'type':j,**d,'candidates':C})
        print('type',j,'masks',len(d['masks']),'rank counts',dict(Counter(map(len,C))),'seconds',round(time.monotonic()-t,1),flush=True)
        for mask in d['masks']:
            I=set(bits(mask));Q=relative(S,mask,d);fixed=[s for i,s in enumerate(S) if i not in I]
            assert {apply_routes(z,Q) for z in V}=={S[i] for i in I}
            for X in C:
                T=fixed+[apply_routes(t,Q) for t in X]
                rr=residual(T,shape,goal)
                lift=member(system_cols(jacobian(T,shape)),rr)
                ct['binary',len(T)]+=1;ct['mod4',len(T)]+=lift
                out.append({'type':j,'mask':mask,'terms_mod2':T,'compatible_mod4':lift})
                if lift:print('MOD4 COMPATIBLE',j,mask,flush=True)
        (H/f'pair49_deep_n{n}_local_results.json').write_text(json.dumps({'types':ans,'counts':[[k,v] for k,v in ct.items()],'new':out},separators=(',',':'))+chr(10))
if __name__=='__main__':main(int(sys.argv[1]))
