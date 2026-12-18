"""Finite exact replacement neighborhoods across the verified Steiner templates."""
import json,sys,time
from pathlib import Path
from itertools import combinations
from e12_cube_multigate_sat import basis,convert
K=101;N=12;POW=[K**i for i in range(N)]
def C(v):return abs(sum(x*y for x,y in zip(v,POW)))
def D(a):
 out=[]
 for p in POW:
    q=a%K;q=q if q<=K//2 else q-K;a=(a-q)//K;out.append(q)
 assert a==0;return tuple(out)

def build(U,T):
    seen=set(U); todo=set(T)-seen;rec={};start=0;p=True
    while p:
        p=False
        for u in list(todo):
            hit=next(((v,u-v) for v in seen if abs(u-v) in seen),None)
            if hit is None:hit=next(((v,-u-v) for v in seen if abs(u+v) in seen),None)
            if hit:
                a,b=hit
                rec[u]=(a,b) if a+b==u else (-a,-b)
                seen.add(u);todo.remove(u);p=True
    return seen,rec
def export(U,R,G):
    G0=set(G);out=[];Q=list(G0)
    for k in Q:
        if k not in R:continue
        for u in R[k]:
            if abs(u) not in G0:G0.add(abs(u));Q.append(abs(u))
    for k,(a,b) in R.items():
        if k in G0:out.append((D(k),D(a),D(b)));assert tuple(x+y for x,y in zip(D(a),D(b)))==D(k)
    return out

def pair_candidates(U,Q):return {abs(x+y) for x in Q for y in U}|{abs(x-y) for x in Q for y in U}

def run():
    U={C(x) for x in basis()};D0=json.load(open('E12-STEINER-ONE-ARC.json'));state=[]
    for B in D0:
        G={C(convert(x)) for x in B['targets']}
        W={C(convert(x)) for a,b,v in B['edges'] for x in (a,b)}-G-U-{0};assert len(W)==7
        tested=0;z=time.monotonic();last=0
        for H in combinations(sorted(W),2):
            Q=G|(W-set(H));B0,R=build(U,Q);gap=Q-B0
            P=pair_candidates(U|Q,gap)-U-Q-{0}
            for h in sorted(P):
                tested+=1
                S,R=build(U,Q|{h})
                a=len(G-S)
                if a<last or last==0:last=a
                if not a:
                    cert=export(U,R,G)
                    if len(cert)<=14:
                        data=dict(phase=B['phase'],result='sat',gates=len(cert),circuit=cert,seconds=time.monotonic()-z)
                        print(data,flush=True);Path('E12-CUBE-POLISH-SUCCESS.json').write_text(json.dumps(data,indent=2)+'\n');return
        state.append(dict(phase=B['phase'],pairs=21,finite_exact_scout=tested,seconds=time.monotonic()-z))
        print(state[-1],flush=True)
    Path('E12-CUBE-POLISH-NO-2TO1.json').write_text(json.dumps(state,indent=2)+'\n')
if __name__=='__main__':run()
