#!/usr/bin/env python3
"""Necessary support atlas for thin and lowrank-rook two-quotient escapes."""
from pair49_shrink import *
def gen(S,m):
    A,B,C=[[t[(m+j)%3] for t in S] for j in (1,2,0)]
    inp=' '.join(map(str,A+B))+chr(10)
    Z=subprocess.run([str(H/'pair49_rank2.run'),'10000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
    hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<10000000
    K={u:r for u,r in map(lambda x:tuple(map(int,x.split())),L)}
    assert sorted(u for u,rk in K.items() if rk==1)==[1<<i for i in range(49)]
    rank=lambda U:len(system_cols(C[i] for i in bits(U)))
    ct=Counter();out={};rooks=[];F={}
    for w in K:
        J=[i for i in range(49) if w^(1<<i) in K]
        for x,y in combinations(J,2):
            u=(1<<x)|(1<<y)
            if w^u not in K:continue
            for z in [-1]+[t for t in J if t>y]:
                if z>=0:
                    t=1<<z
                    if any(w^t^v not in K for v in (1<<x,1<<y,u)):continue
                    u1=u|t
                else:u1=u
                ct['thin_coherent']+=1
                J0=w|u1
                if J0 in F:continue
                F[J0]=J0.bit_count()-rank(J0)
                if F[J0]>=3:
                    ct['thin_possible_supports']+=1;out[str(J0)]=(w,u1)
    for w,r in K.items():
        if r!=2:continue
        for i,j in combinations(range(49),2):
            v=w^(1<<i)^(1<<j)
            if K.get(v)!=2 or v<=w:continue
            U=w|v
            if U.bit_count()-rank(U)<3:continue
            ct['rook_possible_supports']+=1
            rooks.append((w,v,i,j,U))
    return {'mode':m,'counts':ct,'thin':out,'rooks':rooks}
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    Y=[]
    for m in range(3):
        x=gen(S,m);Y.append(x);print(i,m,x['counts'],flush=True)
    (H/f'pair49_escape_lowrank_support_{i}.json').write_text(json.dumps(Y,separators=(',',':'))+chr(10))
