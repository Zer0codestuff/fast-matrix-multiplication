"""Rigorous separator using full factor spans for unresolved nonlinear components."""
from audit_A255_sixteen_component_external_span import *
from binary312_trade_census import load_all,exact,target
from binary312_small_rank_packets_complete6_replay import compress,peel
def solve():
    T=load_all()[0];assert exact(T)==target
    Q=json.loads(Path('binary312_A255_exact_flip_factorized_orbit_result_all_states.json').read_bytes())
    # Only the large local orbit was cut off; all other menus are complete.
    Q=sorted(Q,key=lambda q:-len(q['part']));x=Q[0];assert len(x['part'])==16
    D0=[];rest=[]
    for I in Q[1:]:
        S=set();P=[set()for _ in range(3)]
        for t in I['states']:
            for (p,h,v),j in fields(t):S.add((p,h,v))
            for h in range(3):P[h].update(pair(t0,h)for t0 in t)
        rest.append((I['part'],S,P))
    parts=[x['part']];history=[]
    while True:
        J=sorted(set(sum(parts,[])));K=[Linear(T[i][h]for i in J).p for h in range(3)]
        add=[a for a,S,P in rest if any(contain(K[h],v)for p,h,v in S)]
        if not add:break
        print('macro extend',len(J),add,flush=True)
        history.append(dict(from_size=len(J),added=add))
        parts+=add;rest=[(a,b,c)for a,b,c in rest if a not in add]
    paired=[]
    Y=[list(K[h].values())for h in range(3)]
    for h in range(3):
        q=(h+1)%3;r=(h+2)%3
        W=[]
        for a,b in product(Y[q],Y[r]):
            t=[0]*3;t[q],t[r]=a,b;W.append(pair(t,h))
        F=Linear(F for _,__,Z in rest for F in Z[h]);rank=len(F.p)
        joint=len(Linear(W,n=F).p)
        paired.append(dict(axis=h,macro_full_space_rank=len(W),remaining_space_rank=rank,joint_rank=joint))
    P=[T[i]for i in J];R,n,W=peel(P)
    D1=[dict(slots=q,dims=[len(Linear(T[i][h]for i in q).p)for h in range(3)])for q in parts]
    print('macro',J,'dims',list(map(len,K)),'peeled',n,'core_dims',W,'parts',D1,'paired',paired,flush=True)
    Path('audit_A255_flip_separator_macroblock_result.json').write_text(json.dumps(dict(slots=J,macro_dims=list(map(len,K)),peelable=n,core_dims=W,parts=D1,complete_remaining_components=len(rest),history=history,pair_spaces=paired),indent=2))
if __name__=='__main__':solve()
