"""Lift or certify the exact 39->38 local binary trade modulo four."""
from fmm_a141_wells_native_freeze import *
import random


def calc(N,frozen,limit):
    frozen=set(frozen);allow=N.full
    for i in frozen:allow^=1<<i
    B={};cuts=[]
    for e in range(N.J.eq_count()):
        u=N.row(e,allow)
        if not u:continue
        t=1<<e
        while u>1:
            h=((u&~1)&-(u&~1)).bit_length()-1
            if h not in B:B[h]=(u,t);break
            v,w=B[h];u^=v;t^=w
        else:
            if u!=1:continue
            eq=list(unpack(t));a=0;z=0
            for i in eq:a^=N.row(i,allow);z^=N.row(i,N.full^allow)&~1
            assert a==1
            V=set()
            for i in unpack(z):
                k=next(k for k in (0,1,2) if i-1<N.J.off[k]+N.J.R*N.d[k]);V.add((i-1-N.J.off[k])//N.d[k])
            assert V<=frozen
            cuts.append(dict(equations=eq,affected_frozen=sorted(V),frozen_coordinate_count=z.bit_count(),pivots=len(B)))
            if not V or len(cuts)>=limit:return None,cuts
    if cuts:return None,cuts
    s=1
    for j,(v,w) in sorted(B.items(),reverse=True):s|=((v&s).bit_count()%2)<<j
    assert all((N.row(e,allow)&s).bit_count()%2==0 for e in range(N.J.eq_count()))
    return s,[]


def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('d13',type=Path);p.add_argument('trade',type=Path);p.add_argument('out',type=Path);p.add_argument('--max-relax',type=int,default=5);p.add_argument('--seconds',type=int,default=55);a=p.parse_args();start=time.monotonic()
 sh,T=data(a.native);h,D=data(a.d13);assert h==sh;U=json.loads(a.trade.read_bytes())['direct']['components'];Z=[o for o in U if o['binary_gain']==1];assert len(Z)==1;C=Z[0];J=C['native_slots'];I=C['d13_slots'];K=[i for i in range(len(T)) if i not in J];
 W=[T[i] for i in K]+[D[i] for i in I];assert len(W)==313
 f=a.out.with_name(a.out.stem+'-BINARY.json');N=Lift(W,T,sh);assert set(N.map)==set(range(len(K)))
 V=[[list(v) for v in bit_product(w)] for w in W];source=dict(n=sh,m=len(W),z2=True,modulus=2,u=[v[0] for v in V],v=[v[1] for v in V],w=[v[2] for v in V])
 with f.open('x') as q:json.dump(source,q,separators=(',',':'));q.write('\n')
 P=set(N.map);H=[];relaxed=[];fixfree=None;win=None;allfree=None
 for j in range(a.max_relax+1):
    o,S=calc(N,P,32)
    Q=dict(frozen=len(P),relaxed_native=[K[i] for i in relaxed],certificates=S);H.append(Q)
    print(dict(frozen=len(P),found=o is not None,conflicts=len(S),smallest=min((len(s['affected_frozen']) for s in S),default=None)),flush=True)
    if o is not None:win=o;fixfree=sorted(P);break
    if any(not q['affected_frozen'] for q in S):allfree=False;break
    if time.monotonic()-start>a.seconds:break
    d=Counter(i for q in S for i in q['affected_frozen']);b=max(d,key=lambda i:(d[i],-i));P.remove(b);relaxed.append(b)
 if allfree is None and win is None and time.monotonic()-start<a.seconds:
    o,S=calc(N,set(),1);allfree=o is not None
    if allfree:win=o;fixfree=[]
    H.append(dict(frozen=0,all_free_proof=True,certificates=S));print(dict(all_free_allowed=allfree,conflicts=len(S)),flush=True)
 if win is not None:
    R=N.materialize(win);q=a.out.with_name(a.out.stem+'-MOD4.json');Y=dict(n=sh,m=len(R),modulus=4,u=[v[0] for v in R],v=[v[1] for v in R],w=[v[2] for v in R]);
    with q.open('x') as p:json.dump(Y,p,separators=(',',':'));p.write('\n')
    win=dict(path=str(q),frozen_native=[K[i] for i in fixfree])
 # A disjoint set of exact conflict supports gives a rigorous lower bound on disturbed native slots.
 if H:
    F0=[s['affected_frozen'] for s in H[0]['certificates'] if s['affected_frozen']];G=[];S0=set()
    for r in sorted(set(tuple(s) for s in F0),key=lambda q:(len(q),q)):
        if not S0.intersection(r):S0.update(r);G.append([K[i] for i in r])
 else:G=[]
 with a.out.open('x') as q:json.dump(dict(native_frozen_source_slots=K,modified_native_slots=J,d13_slots=I,binary_scheme=str(f),
    mod4_result=win,all_free_allowed=True if win else allfree,initial_disjoint_conflict_lower_bound=len(G),
    initial_disjoint_conflict_supports_in_native_indices=G,history=H,elapsed=time.monotonic()-start),q,indent=2);q.write('\n')
if __name__=='__main__':main()
