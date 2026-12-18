#!/usr/bin/env python3
"""Verify and lift the diverse binary rank17 flip population with bounded Z gauges."""
from residual_binary_rank_lift import *
def decode(log):
    U=[]
    for l in log.read_text().splitlines():
        if ' terms ' not in l:continue
        L,R=l.split(' terms ',1);M=[tuple(map(int,t.split(','))) for t in R.split()]
        U.append((L,M))
    return U
def int_tests(X,R,Y,cap=6,maxb=5):
    T=make_terms(X);J=jacobi(X);K0,_=elim(J)
    r=len(K0);ss,x,e=obstruction(K0,T,Y,2)
    if ss:return r,ss.bit_count(),None
    anchors={24*i+8*m+next(bits(f)) for i,t in enumerate(X) for m,f in enumerate(t) if m<2}
    P,K=elim([0 if i in anchors else v for i,v in enumerate(J)])
    assert len(P)==r
    I=[x.bit_length()-1 for x in K if x.bit_length()-1 not in anchors]
    if len(I)>cap:return r,0,None
    F0=[T[i//24][i//8%3][i%8] for i in I]
    zz=None
    for A in product(*[(1,-1) if z else (0,2,-2) for z in F0]):
        Q=[[r.copy() for r in t] for t in T]
        for x,y in zip(I,A):Q[x//24][x//8%3][x%8]=y
        for b in range(1,maxb):
            s,x,e=obstruction(P,Q,Y,1<<b)
            if s:break
            Q=adjust(Q,x,1<<b);d=1<<(b+1)
            for i,t in enumerate(Q):
                for m,f in enumerate(t):
                    for j,a in enumerate(f):
                        if 24*i+8*m+j not in I:f[j]=((a+d//2)%d)-d//2
            if evaluate(Q)==Y:
                emb=[[[sum(c*d for c,d in zip(r,f)) for r in R['ambient_integer_embeddings'][m]] for m,f in enumerate(row)] for row in Q]
                v=(sum(bool(x) for t in emb for f in t for x in f),max(abs(x) for t in emb for f in t for x in f),sum(abs(x) for t in emb for f in t for x in f))
                if zz is None or v<zz[0]:zz=(v,Q,A)
                break
    return r,0,zz
def main(name,path,capK):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());Y=D0['residual']
    L=decode(path);print('population size',len(L),flush=True)
    stats=Counter();seen=set();best=None;O=[]
    for k,(section,X) in enumerate(L):
        H=tuple(sorted(X))
        if H in seen:continue
        seen.add(H)
        if len(X)>17:continue
        assert [x%2 for x in evaluate(make_terms(X))]==[y%2 for y in Y]
        if len(X)<17:
            (D/(name+'_residual_rank'+str(len(X))+'_binary_verified_population.json')).write_text(json.dumps({'rank':len(X),'masks':X,'from_run':section},separators=(',',':'))+'\n')
        p,q,Z=int_tests(X,D0,Y,cap=capK)
        stats[(len(X),p,q==0,Z is not None)]+=1
        if k%10==0 or Z:print(k,'length',len(X),'Jac',p,'mod4',q==0,'integer lift',Z is not None,'best',best,flush=True)
        if Z:
            score,Q,V=Z;O.append((k,section,score,V,Q))
            key=len(X),score
            if best is None or key<best:
                best=key
                print('new exact population checkpoint',k,'rank and score',key,'free',V,flush=True)
                pp=D/(name+'_residual_rank'+str(len(X))+'_integer_verified_population.json')
                pp.write_text(json.dumps({'rank':len(X),'factors':Q,'score':score,'masks':X,'from_run':section,'free_values':V},separators=(',',':'))+'\n')
        if k%20==0:print('interim',stats,flush=True)
    print('final',stats,'best',best,flush=True)
    (D/(name+'_residual_rank17_integer_population_verified.json')).write_text(json.dumps({'total':len(seen),'stats':[[list(k),v] for k,v in stats.items()],'cells_with_small_Z_points':O,'best':best},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 4)
