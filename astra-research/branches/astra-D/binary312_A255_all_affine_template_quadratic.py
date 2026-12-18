"""One exact quadratic F2 solve for all feasible pure-nine template placements."""
from binary312_A255_all_affine_five import axes
from binary312_trade_census import *
from binary312_small_rank_packets_complete6_replay import exact_small,compress,expand
from binary312_patch_relations import reduce
from itertools import chain
import subprocess
def qb(T,H):
    n=55
    pairs=list(combinations(range(n),2));off={p:i+n for i,p in enumerate(pairs)}
    cache={}
    def prod0(u,v):
        if not (u and v):return 0
        key=(min(u,v),max(u,v));z=cache.get(key)
        if z is None:
            z=0
            for i,j in product(bits(u),bits(v)):
                z^=1<<(i if i==j else off[min(i,j),max(i,j)])
            cache[key]=z
        return z
    D={}
    for i in range(275,313):
        A=[(j,T[i][0]>>j&1,v)for j,v in enumerate(H[0][i])if v or T[i][0]>>j&1]
        B=[(j,T[i][1]>>j&1,v)for j,v in enumerate(H[1][i])if v or T[i][1]>>j&1]
        C=list(bits(T[i][2]))
        for (a,e,u),(b,f,v)in product(A,B):
            w=prod0(u,v)^(u if f else 0)^(v if e else 0)
            if w:
                for c in C:
                    z=(a*63+b)*63+c
                    D[z]=D.get(z,0)^w
    K={};defs={}
    for z,r in D.items():
        w=r
        while w:
            h=w.bit_length()-1
            q=K.get(h)
            if q is None:K[h]=w;defs[h]=z;break
            w^=q
    print('quadratic coords',len(D),'independent',len(K),'pairs/cache',len(cache),flush=True)
    return 55+len(pairs),pairs,K,defs
def model(z,T,H):
    X=[list(t)for t in T]
    for h in range(2):
        for i in range(275,313):X[i][h]^=sum(((w&z).bit_count()%2)<<j for j,w in enumerate(H[h][i]))
    return [tuple(t)for t in X]
def solve_sat(opt):
    U,H,_=axes();M=[U[q]for q in 'uv'];T=load_all()[0];assert exact(T)==target
    Q=json.loads(Path('binary312_A255_all_affine_W_exception_groups.json').read_bytes())
    allp=Path('binary312_A255_all_affine_template_filter_result.json')
    if not allp.exists():allp=Path('binary312_A255_all_affine_template_filter_partial.json')
    K0=json.loads(allp.read_bytes())['linear_contact']
    d,pairs,B,coords=qb(T,H);CL=[];XR=[([i+1 for i in bits(w)],0)for w in B.values()]
    n=d
    for i,(a,b)in enumerate(pairs,56):
        CL.extend([[-i,a+1],[-i,b+1],[i,-a-1,-b-1]])
    aliases={}
    def output(S,r=0):
        nonlocal n
        if not S:return False if not r else True
        if S.bit_count()==1:return (S.bit_length() if not r else -S.bit_length())
        if S not in aliases:
            n+=1;aliases[S]=n;XR.append(([i+1 for i in bits(S)]+[n],0))
        v=aliases[S];return v if not r else -v
    def raw(h,J):
        n1=len(M[h][0]);C=[0]*n1;R=[0]*n1
        for j in J:
            for i,v in enumerate(H[h][j]):C[i]^=v;R[i]^=M[h][j][i]&1
        return tuple(zip(C,R))
    keys={};sels=[]
    for q in K0:
        g=q['U_or_V_rank1_axis'];k=1-g
        R=Q[q['group']]['slots']
        marker=(g,tuple(R),tuple(q['required_B_kernel_masks']))
        if marker in keys:continue
        n+=1;s=n;sels.append(s);keys[marker]=(s,q)
        def constraint(w,r):
            if not w:
                if r:CL.append([-s])
                return
            v=output(w)
            CL.append([-s,v if r else -v])
        for j in R[1:]:
            for w,r in raw(g,[R[0],j]):constraint(w,r)
        C0=[]
        for w,r in raw(g,[R[0]]):
            v=output(w,r)
            if v is True:C0=None;break
            if v is not False:C0.append(v)
        if C0 is not None:CL.append([-s]+C0)
        for mask in q['required_B_kernel_masks']:
            for w,r in raw(k,list(bits(int(mask,16)))):constraint(w,r)
    if not sels:raise RuntimeError('no affine candidate')
    CL.append(sels)
    Cfile=opt.output.with_suffix('.xcnf')
    with Cfile.open('w')as f:
        print('p cnf',n,len(CL)+len(XR),file=f)
        for c in CL:print(*c,0,file=f)
        for L,r in XR:print('x'+str(L[0] if r else -L[0]),*L[1:],0,file=f)
    print('placements',len(sels),'vars',n,'clauses',len(CL),'xors',len(XR),'source contacts',len(K0),allp.name,flush=True)
    result=dict(placements=len(sels),xors=len(XR),clauses=len(CL),vars=n,candidate_snapshot=allp.name)
    cms='../astra-F/sat-local/cms/build/cryptominisat5'
    rawlog=opt.output.with_name(opt.output.stem+'_solver.log')
    with rawlog.open('w')as w:
        try:q=subprocess.run([cms,'--maxtime',str(opt.limit),'--verb','0',str(Cfile)],stdout=w,stderr=w,timeout=opt.limit+8)
        except subprocess.TimeoutExpired:q=None
    ok=None if q is None or q.returncode not in (10,20) else q.returncode==10
    result.update(status=ok)
    if ok:
        V={int(x)for l in rawlog.read_text().splitlines()if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        A=sum(1<<(i-1)for i in V if i<=55);TT=model(A,T,H)
        assert exact(TT)==target
        all_active=[t for t in TT if all(t)];bench=reduce(TT)
        if len(bench)<313:
            assert exact(bench)==target
            result.update(binary_rank=len(bench),scheme=sorted(bench),direct_drop=True,point=hex(A))
        winners=[]
        for (s,q) in keys.values():
            if s not in V:continue
            R=q['nine_packet'];target0=[TT[i]for i in R];d0,T0,B0=compress([t for t in target0 if all(t)])
            z=exact_small(d0,tuple(sorted(exact(T0))),8)
            if z is None:continue
            S0=reduce([t for i,t in enumerate(TT)if i not in R]+expand(z,B0));assert exact(S0)==target and len(S0)<313
            winners.append(dict(rank=len(S0),packet=q,scheme=sorted(S0)))
        result.update(point=hex(A),binary_wins=winners,checked_full_rank_before_local_move=len(all_active))
        print('exact full mod2',len(all_active),'winners',len(winners),'direct',len(bench),flush=True)
    print({k:v for k,v in result.items()if k not in ('binary_wins','scheme')},flush=True)
    opt.output.write_text(json.dumps(result,indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--limit',type=int,default=125);solve_sat(P.parse_args())
