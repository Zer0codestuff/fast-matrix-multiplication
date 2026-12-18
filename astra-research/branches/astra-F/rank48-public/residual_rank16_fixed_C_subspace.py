#!/usr/bin/env python3
"""Use tight-slice row/column spaces to solve a prescribed C code exactly."""
from residual_rank16_fixed_C_code import *
from residual_rank17_saturated_pencil_exact import span
def prepare(name,X,light):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    T,revert,M,Mi=light_change(Q,light)
    rows=[light]+[1<<i for i in range(8) if i!=next(bits(light))]
    X0=sorted(X,key=lambda u:((u&light).bit_count()%2==0,u))
    assert sum((u&light).bit_count()%2 for u in X0)==8
    Z=[sum(((a&c).bit_count()%2)<<j for j,a in enumerate(rows)) for c in X0]
    A=[set(range(256)) for z in Z];B=[set(range(256)) for z in Z];K=[];P=[]
    S=slices(T,2)
    for x in range(1,256):
        B0=choose_comb(S,x);BT=mat_trans(B0);r=rank(B0)
        I=[i for i,z in enumerate(Z) if (x&z).bit_count()%2]
        if len(I)<r:return False,('rank-slice',x,len(I),r)
        if len(I)<=r+1:
            # Slices stored as row masks; row and column spaces are span(B0) and span(BT).
            P.append((len(I)-r,x,I,span(BT),span(B0)))
    for k,x,I,U,V in P:
        if k==0:
            for i in I:
                A[i]&=U;B[i]&=V
                if len(A[i])==1 or len(B[i])==1:return False,('zero-tight-factor',x,i)
    A0=[[v for v,a in system(sorted(q)).values()] for q in A]
    B0=[[v for v,a in system(sorted(q)).values()] for q in B]
    for k,x,I,_,__ in P:
        if k:continue
        for L in (A0,B0):
            if rank([a for i in I for a in L[i]])<len(I):return False,('overall-tight-dimension',x,len(I))
            for a,b in itertools.combinations(I,2):
                if rank(L[a]+L[b])<2:return False,('tight-pair-coincidence',x,a,b)
            # If every active domain is the full target space, no proper subset can fail Rado.
            if all(len(L[i])==len(I) for i in I):continue
            for j in range(3,len(I)):
                for S0 in itertools.combinations(I,j):
                    if any(len(L[i])>=j for i in S0):continue
                    if rank([v for i in S0 for v in L[i]])<j:return False,('Rado-tight-subset',x,S0)
    return True,(Q,T,revert,Z,A0,B0,P)
def encode2(T,Z,A0,B0,P,native,near):
    C=CNF(native=native)
    Y=[]
    def ft(B):
        U=[C.new() for b in B];F=[]
        for j in range(8):
            w=False
            for x,m in zip(U,B):
                if m>>j&1:w=C.XOR(w,x)
            F.append(w)
        return F
    for A,B in zip(A0,B0):Y.append([ft(A),ft(B)])
    for i,j in itertools.product(range(8),repeat=2):
        C.assert_parity([C.AND(u,v) for u,v in zip(Y[i][0],Y[j][1])],i==j)
    for i in range(15):
        if Z[i]!=Z[i+1]:continue
        eq=True
        for a,b in reversed(list(zip(Y[i][0],Y[i+1][0]))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
    for i,j in itertools.product(range(8),repeat=2):
        U=[C.AND(t[0][i],t[1][j]) for t in Y]
        for k in range(8):
            C.assert_parity([v for v,x in zip(U,Z) if x>>k&1],T[64*i+8*j+k])
    def parityform(f,m):
        x=False
        for v in bits(m):x=C.XOR(x,f[v])
        return x
    if near:
        for k,x,I,A,B in P:
            if k!=1:continue
            modes=[]
            for m,Q in enumerate((A,B)):
                F=[y for y in range(1,256) if all(not (q&y).bit_count()%2 for q in Q)]
                F0=[v for v,a in system(F).values()]
                z=True
                for i in I:
                    for m0 in F0:z=C.AND(z,C.NEG(parityform(Y[i][m],m0)))
                modes.append(z)
            C.add(*modes)
    return C,Y
def solve_one(name,path,light,budget):
    R=json.loads(path.read_text());Xs=R['masks'];ok,out=prepare(name,Xs,light)
    if not ok:
        print('projected binary rank16 impossible for C code',path.stem,light,out,flush=True)
        return False,'subspace',out
    Q,T,revert,Z,A0,B0,P=out
    C,Y=encode2(T,Z,A0,B0,P,native=False,near=True)
    s=Cadical195(bootstrap_with=C.clauses,with_proof=True);s.conf_budget(budget)
    t=time.monotonic();R=s.solve_limited();stats=s.accum_stats();elapsed=time.monotonic()-t
    p0=D/(path.stem+'_full_AB_subspace')
    print('full rank16 fixed C code subspace result',R,'path',path.stem,'domain bits',sum(map(len,A0))+sum(map(len,B0)),
          'stats',stats,'wall',round(elapsed,3),flush=True)
    if R is False:
        cnf=('p cnf %d %d\n'%(C.n,len(C.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in C.clauses)+'\n').encode()
        proof=('\n'.join(s.get_proof())+'\n').encode()
        (D/'proofs'/(p0.name+'.cnf.gz')).write_bytes(gzip.compress(cnf,mtime=0))
        (D/'proofs'/(p0.name+'.drat.gz')).write_bytes(gzip.compress(proof,mtime=0))
    if R is True:
        SS=set(i for i in s.get_model() if i>0);SV={i:i in SS for i in range(1,C.n+1)}
        U=revert([tuple(sum(C.val(v,SV)<<i for i,v in enumerate(y)) for y in row)+(z,) for row,z in zip(Y,Z)])
        assert [sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in U)%2 for i,j,k in itertools.product(range(8),repeat=3)]==Q
        print('VERIFIED BINARY RANK16',U,flush=True)
        (D/(name+'_residual_rank16_binary_verified_fixed_C_code.json')).write_text(json.dumps({'rank':16,'masks':U,'from_code':path.name},separators=(',',':'))+'\n')
    return R,'sat',stats
def main(name,light,budget):
    import re
    A=sorted((D/'fixed-code-candidates').glob(name+'_local_C_repair_light'+str(light)+'_*.json'))
    out=[];ct=Counter()
    for path in A:
        z,k,q=solve_one(name,path,light,budget)
        out.append((path.name,z,k,q));ct[(str(z),k)]+=1
        if z is True:break
    print('summary',ct,flush=True)
    (D/(name+'_rank16_local_C_light'+str(light)+'_subspace_results.json')).write_text(json.dumps({'cases':out,'counts':[[k,v] for k,v in ct.items()]},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
