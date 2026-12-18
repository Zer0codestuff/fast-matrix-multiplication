"""Check a completed exact rational-function certificate, without solving."""
from collections import defaultdict
import json,sys
from sympy import Poly,QQ,symbols,sympify
from five_cut_symbolic_relations import HERE,z,State,as_tuple,init,orbcol,prop,raw_ratio,zero,one,K


def specializations(co):
    m=symbols('m');denoms={Poly(x.denom.as_expr(),m,domain=QQ).monic() for x in co}
    for p in denoms:
        assert not any(u.q==1 and u>=7 for u in p.ground_roots()), p
    return sorted(str(p.as_expr()) for p in denoms)


def verify(path):
    init(5);S=State();data=json.load(open(path));n=0;zero_ors=0;scope=[];all_values=[];killed=set();known=[]
    from five_cut_symbolic import decode
    S0=json.load(open(HERE/'five-cut-death-seed.json'))['stages'];S1=json.load(open(HERE/'five-cut-relations-m9.json'))['relations']
    for stage in S0:
        for name,_,_ in stage:killed.add(decode(as_tuple(name)))
    for h in data:
        if 'merge' in h:
            G,H=as_tuple(h['merge']);c=K.from_expr(sympify(h['coeff']));assert c and c*raw_ratio(S,1,G,H)==-one
            assert G not in killed and H not in killed;killed.add(G);S.mods.append((1,G,{H:c}));n+=1;all_values.append(c)
            known.append(['merge',G,H]);print('merge verified',G,H,flush=True)
            continue
        j=h['factor'];P=as_tuple(h['pivot']);C={as_tuple(k):K.from_expr(sympify(v)) for k,v in h['relation']};assert C[P]==one
        total=defaultdict(lambda:zero)
        for t,c in C.items():
            if t==P or c:assert t not in killed
            if c:
                for r,v in orbcol(S,j,t).items():total[r]+=c*v
        assert not any(total.values()),(h['stage'],next((r,v) for r,v in total.items() if v))
        zero_ors+=len(total);drop=[decode(as_tuple(t)) for t in S1[h['stage']]['drop_symbols']]
        for t in drop:
            assert all(i<6 for i in t[1]) and t not in killed
            assert prop(S,j,P,t)==C[t];killed.add(t);n+=1
        S.mods.append((j,P,C));all_values.extend(C.values());known.append(['pair',j,P,len(total),len(drop)]);print('pair exact',known[-1],flush=True)
    scope=specializations(all_values)
    out=dict(checked='exact pair identities in Q(m)',domain='integer m>=7',additional_eliminations=n,
             coefficient_orbits_checked=zero_ors,denominators=scope,steps=known)
    print(json.dumps(out,indent=2));(HERE/'five-cut-symbolic-relations-verification.json').write_text(json.dumps(out,indent=2))

if __name__=='__main__':verify(HERE/'five-cut-symbolic-relations.json' if len(sys.argv)==1 else sys.argv[1])
