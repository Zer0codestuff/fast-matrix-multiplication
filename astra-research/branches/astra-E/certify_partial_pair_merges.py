"""Certify linearly growing duplicate pair eliminations following A0 and A2."""
from collections import Counter
from functools import lru_cache as memo
import json,sys
from pathlib import Path
from sympy import Poly,QQ,symbols,sympify
from five_cut_symbolic import K,m,zero,one,vs,co,init,cuts,decode
from six_cut_partial_symbolic import PartialCut,ix
from partial_chain_symbolic import terminal_coords,HERE
from five_cut_symbolic_relations import as_tuple


def tri(typ,a,b,c,k=0): return typ,(a,b,c),k


def edge(a,b,k):return 'edge',(a,b),k


def a0pairs():
    p=[(1,tri('triangle_cube',5,0,2),tri('triangle',5,0,2)),
       (1,tri('triangle',0,2,5),tri('triangle',2,5,0,3)),
       (1,tri('triangle',2,5,3,3),tri('triangle',3,2,5)),
       (1,tri('triangle_cube',5,3,2),tri('triangle',5,3,2))]
    return p+[(2,edge(a,0,3),edge(a,0,10)) for a in (4,5,6)]


def a2pairs():
    p=[]
    for a in (4,6,5):
        p.append((1,tri('triangle',2,a,3,3),tri('triangle',3,2,a)))
        if a!=5:p.append((1,tri('triangle_cube',2,a,3),tri('triangle',a,3,2)))
    return p+[(1,edge(1,2,11),edge(2,1,5)),(1,tri('triangle',2,-1,3,3),tri('triangle',3,2,-1)), (1,tri('triangle_cube',-1,3,2),tri('triangle',-1,3,2))]


class SpecializedState:
    def __init__(self):self.mods=[]
    @memo(None)
    def c(self,s,j,T,U,V):
        if s==0:return co(6,j,T,U,V)
        q=self.c(s-1,j,T,U,V);k,P,C=self.mods[s-1]
        if k==j and T in C:return q-C[T]*self.c(s-1,j,P,U,V)
        return q
    def value(self,j,T,U,V):return self.c(len(self.mods),j,T,U,V)


def augment(S):
    post=json.load(open(HERE/'five-cut-symbolic-relations.json'));h=set()
    for t in post:
        if 'merge' in t:
            G,H=as_tuple(t['merge']);c=K.from_expr(sympify(t['coeff']));S.mods.append((1,G,{H:c}));h.add(G)
        else:
            j=t['factor'];P=as_tuple(t['pivot']);q={as_tuple(k):K.from_expr(sympify(v)) for k,v in t['relation']};S.mods.append((j,P,q))
            R=json.load(open(HERE/'five-cut-relations-m9.json'))['relations'][t['stage']]
            h.update(decode(as_tuple(t)) for t in R['drop_symbols'])
    return h


def prop(S,j,p,H,R):
    rat=None;n=0
    for u,v in terminal_coords(H,j,R):
        a=S.value(j,p,u,v);b=S.value(j,H,u,v);n+=1
        if a:
            q=b/a
            if rat is None:rat=q
            elif q!=rat:return None,[u,v,str(a),str(b),str(rat)],n
        elif b:return None,[u,v,'0',str(b)],n
    return rat,None,n


def run(key,aug):
    init(5);j=0 if key=='a0' else 4;A=json.load(open(HERE/'six-cut-partial-scout-d9.json'));P=A['results'][j];G=PartialCut(P,A['d']);cuts.append(G)
    delta=[set() for _ in range(3)];delta[P['cut'][0]].add(ix(P['original'],A['d']));S=SpecializedState();H=set()
    D=json.load(open(HERE/'five-cut-death-seed.json'))['stages'];H.update(decode(as_tuple(t)) for z in D for t,_,_ in z)
    H.update(decode(as_tuple(t)) for t,_,_ in P['death_seed']);H.update(augment(S) if aug else set())
    taken=set();out=[];N=0;counts=Counter();coeffs=[]
    for j,L,R in (a0pairs() if key=='a0' else a2pairs()):
        assert L not in taken and R not in taken;taken.update((L,R))
        if L in H or R in H:
            out.append(dict(src=L,dst=R,factor=j,valid=False,reason='tag already dead'));continue
        assert vs(*L[1])==vs(*R[1]);active=len(vs(*L[1]));assert active in (0,1)
        a,b=(j+1)%3,(j+2)%3;q0,x,n=prop(S,a,L,R,delta);q1,y,n1=prop(S,b,L,R,delta);N+=n+n1
        if q0 is None or q1 is None or not (q0 and q1):
            out.append(dict(src=L,dst=R,factor=j,valid=False,reason='nonproportional',counterexample=(x,y)));continue
        q=q0*q1;coeffs.extend([q0,q1,q]);counts[active]+=1
        equal=all(not (S.value(j,L,u,v)+q*S.value(j,R,u,v)) for u,v in terminal_coords(L,j,delta))
        if equal:counts[active]+=1
        out.append(dict(src=L,dst=R,factor=j,valid=True,ratio=str(q),factor_ratios=[str(q0),str(q1)],both_cancel=equal))
    z=symbols('m');denoms={Poly(x.denom.as_expr(),z,domain=QQ).monic() for x in coeffs}
    for p in denoms:assert not any(i.q==1 and i>=7 for i in p.ground_roots()), p
    ans=dict(key=key,e12_augmented=aug,symbolic_coefficients=N,additional_death_count=dict(sorted(counts.items())),
             denominators=sorted(str(p.as_expr()) for p in denoms),steps=out)
    (HERE/f'partial-{key}-merge-certificate-{"e12" if aug else "pure"}.json').write_text(json.dumps(ans,indent=2));print(json.dumps(ans,indent=2),flush=True)

if __name__=='__main__':run(sys.argv[1],len(sys.argv)>2 and sys.argv[2]=='e12')
