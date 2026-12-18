"""Can one fixed E32 anchor join E33's shared three-edge trace palette?"""
from itertools import product, permutations
from collections import defaultdict,deque
from functools import lru_cache as memo
from pathlib import Path
import json,sys,time

HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from certify_B1_postmerge_symbolic import setup_B,gauge
from certify_B60_physical_shift import oracle
from certify_e20_boundary_completion import canon as label_canon,key_coords,load_map
from five_cut_symbolic import co,K,m,zero,one,vs,virtual_sum,row_options

def ar(t,p):
    k,V,b=t;i,j,l=V;a,c=(2,1) if b==0 else (1,2)
    if k=='triangle_cube':return [(b,i,j,1),(b,j,l,1),(b,l,i,1)]
    if p==0:return [(a,j,l,1),(c,l,i,1),(b,i,j,-1)]
    if p==1:return [(a,i,j,1),(c,j,l,1),(b,l,i,-1)]
    return [(a,l,i,1),(c,i,j,1),(b,j,l,-1)]
def fixcanon(T):
    k,V,b=T
    def rep(Q):
        L={};return tuple(a if a<6 else L.setdefault(a,6+len(L)) for a in Q)
    n=min(rep(V[i:]+V[:i]) for i in range(3)) if k=='triangle_cube' else rep(V)
    return k,n,b

def qverts(f):
    A=[('triangle',q,b) for q in permutations((f,6,7)) for b in (0,3)]
    A.extend(('triangle_cube',q,b) for q in ((f,6,7),(f,7,6)) for b in (0,3))
    return A

def solve(rows):
    # Each equation a*x+b*y=c is an edge of a signed affine graph; an
    # elimination cycle either fixes the representative value or contradicts.
    G=defaultdict(list)
    for k,j,s,b,q,T,u,v in rows:
        a=-s*b;d=q*b
        G[k].append((j,a,d));G[j].append((k,a,-a*d))
    V={};bad=[];components=0;pins=0
    for root in G:
        if root in V:continue
        components+=1;V[root]=(1,zero);pending=deque([root]);fix=None
        while pending:
            i=pending.popleft();a,b=V[i]
            for j,s,c in G[i]:
                t,u=s*a,s*b+c
                if j not in V:V[j]=(t,u);pending.append(j);continue
                q,w=V[j]
                if q==t:
                    if w!=u:bad.append((i,j,str(w-u)))
                else:
                    x=(u-w)/(q-t)
                    if fix is None:fix=x;pins+=1
                    elif fix!=x:bad.append((i,j,str(x-fix)))
    return dict(variables=len(G),equations=len(rows),components=components,pins=pins,contradictions=len(bad),first=bad[:1])

def backend():
    start=time.monotonic();B=setup_B();D={j:(L,Q) for j,L,Q in oracle()};X=load_map()
    raw0=next(q['pivot'] for q in json.load(open(E/'five-cut-symbolic-relations.json')) if q.get('factor')==0)
    P0=(raw0[0],tuple(raw0[1]),raw0[2])
    drop=[{(0,0)},set(),{(0,2)}]
    C0=[[u for u in row_options(k,5) if u not in drop[k]]+list(product(range(2),range(6,11))) for k in range(3)]
    @memo(None)
    def target(p,T,u,v):
        b=B(p,T,u,v)
        if p in D:
            L,Q=D[p];q=Q.get(fixcanon(T))
            if q:b+=sum((a*B(p,t,u,v) for a,t in zip(q,L) if a),zero)
        return b/gauge(T) if p==0 else b
    @memo(None)
    def raw(p,T,u,v):
        b=co(6,p,T,u,v)
        if p==2:
            b+=sum((virtual_sum((*T[1],u[1],v[1]),lambda s:co(6,p,T,(a,s),(0,0))*X.get(key_coords((a,s),u,v),zero)) for a in (0,1)),zero)
        return b
    @memo(None)
    def y(p,k,a,b,u,v):
        t=('bulk_y',(a,b),k);w=raw(p,t,u,v)
        if a>=6 and b>=6 and a!=b:
            r=raw(0,P0,u,v) if not p else B(p,D[p][0][0],u,v)
            w+=(1 if k in (0,3) else -1)*r/3
        return w
    return target,raw,y,C0,lambda p,u,v:raw(0,P0,u,v) if not p else B(p,D[p][0][0],u,v)

def main():
    start=time.monotonic();target,raw,y,C0,tail=backend()
    if '--simple' in sys.argv:
        from itertools import combinations
        from collections import Counter
        stats=[]
        for p in (0,1,2):
            U=defaultdict(Counter);samples=defaultdict(list)
            for I in combinations(range(9),3):
                b0=sum(a<6 for a in I)
                if tuple(a for a in I if a>=6)!=tuple(range(6,9-b0)):continue
                V=[('triangle',q,j) for q in permutations(I) for j in (0,3)]+[('triangle_cube',q,j) for q in ((I[0],I[1],I[2]),(I[0],I[2],I[1])) for j in (0,3)]
                W=[(T,ar(T,p)) for T in V]
                for T,A in W:
                    r=sum((one if c in (0,3) else -one)*s*(one if (a<6)==(b<6) else -one/2) for c,a,b,s in A)/3
                    for u,v in product(C0[p],C0[(p+1)%3]):
                        # Coordinates may use two extra dummy ordinary labels; add a fifth for cubic terms.
                        w=target(p,T,u,v)-sum((s*raw(p,('bulk_y',(a,b),c),u,v) for c,a,b,s in A),zero)
                        q=w-r*tail(p,u,v)
                        U[b0]['checks']+=1
                        if q:
                            U[b0]['violations']+=1
                            if len(samples[b0])<5:samples[b0].append((T,u,v,str(w),str(q)))
            stats.append(dict(phase=p,by_fixed_count={k:dict(**U[k],samples=samples[k]) for k in sorted(U)}))
            print(stats[-1],time.monotonic()-start,flush=True)
            (HERE/'E33-E32-ANCHOR-COHERENCE-QM-simple.json').write_text(json.dumps(stats,indent=2)+'\n')
        return
    ledger=[]
    for f in range(6):
        result=[]
        for p in (0,1,2):
            rows=[]
            for T in qverts(f):
                W=ar(T,p);L=[(c,a,b,s) for c,a,b,s in W if a<6 or b<6];assert len(L)==2
                def ID(q,u,v):
                    c,a,b,s=q;z=key_coords((0,max(a,b)),u,v)
                    return (int(a>=6),c,z[1],z[2]),s
                for u,v in product(C0[p],C0[(p+1)%3]):
                    k,s=ID(L[0],u,v);j,r=ID(L[1],u,v)
                    d=target(p,T,u,v)-sum((s0*y(p,c,a,b,u,v) for c,a,b,s0 in W),zero)
                    rows.append((k,j,s,r,d,T,u,v))
            ans=solve(rows);result.append(dict(phase=p,**ans))
        ledger.append(dict(fixed_anchor=f,phases=result,all_coherent=all(q['contradictions']==0 for q in result)))
        print(ledger[-1],'seconds',round(time.monotonic()-start,1),flush=True)
        (HERE/'E33-E32-ANCHOR-COHERENCE-QM.json').write_text(json.dumps(ledger,indent=2)+'\n')

if __name__=='__main__':main()
