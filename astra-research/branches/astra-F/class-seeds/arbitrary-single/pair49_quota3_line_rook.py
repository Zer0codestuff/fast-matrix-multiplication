#!/usr/bin/env python3
"""Necessary support atlas for thin and lowrank-rook two-quotient escapes."""
from pair49_shrink import *
def gen(S,m,F):
    A,B,C=[[t[(m+j)%3] for t in S] for j in (1,2,0)]
    inp=' '.join(map(str,A+B))+chr(10)
    Z=subprocess.run([str(H/'pair49_rank2.run'),'10000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
    hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<10000000
    K={u:r for u,r in map(lambda x:tuple(map(int,x.split())),L)}
    assert sorted(u for u,rk in K.items() if rk==1)==[1<<i for i in range(49)]
    rank=lambda U:len(system_cols(C[i] for i in bits(U)))
    ct=Counter();rooks=[];F0=defaultdict(set)
    for q,Y,u in F['bucket_entries']:F0[u].add(len(Y))
    for w,r in K.items():
        if r!=2:continue
        for i,j in combinations(range(49),2):
            v=w^(1<<i)^(1<<j)
            if K.get(v)!=2 or v<=w:continue
            U=w|v
            for z,k in F0.items():
                if not U&z:continue
                J=U|z
                if J.bit_count()<6+min(k) or J.bit_count()-rank(J)<4:continue
                ct['rook_possible_supports']+=1
                rooks.append((w,v,i,j,U,z,J))
    return {'mode':m,'counts':ct,'rooks':rooks}
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    Y=[];B=json.loads((H/f'pair49_quota3_three_active_{i}.json').read_text())
    for m in range(3):
        x=gen(S,m,B[m]);Y.append(x);print(i,m,x['counts'],flush=True)
    (H/f'pair49_quota3_line_rook_{i}.json').write_text(json.dumps(Y,separators=(',',':'))+chr(10))
