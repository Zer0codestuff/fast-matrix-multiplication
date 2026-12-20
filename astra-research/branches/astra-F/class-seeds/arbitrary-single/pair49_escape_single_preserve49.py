#!/usr/bin/env python3
"""Enumerate genuine length-49 binary rank-preserving one-dimensional escapes, and test mod4."""
from pair49_shrink import *

def one_escape(T,m,ct,out):
    a,b=(m+1)%3,(m+2)%3
    A,B,C=[[t[y] for t in T] for y in (a,b,m)]
    mat=lambda x,y:sum(y<<(16*k) for k in bits(x))
    nat=[mat(x,y) for x,y in zip(A,B)]
    r=len(system_cols(nat));ct['pairrank',r]+=1
    assert r==49 and len(set(A))==len(set(B))==len(set(C))==49
    K={}
    for i,x in enumerate(nat):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in K:K[k]=(x,z);break
            y,u=K[k];x^=y;z^=u
        assert x
    J=sorted(K,reverse=True)
    def quo(x):
        z=0
        for k in J:
            if x>>k&1:u,v=K[k];x^=u;z^=v
        return x,z
    O=subprocess.run([str(H/'pair49_rank2.run'),'10000000','49'],input=' '.join(map(str,A+B))+chr(10),encoding='utf-8',capture_output=True,check=True)
    l=O.stdout.splitlines();assert l[1].startswith('summary nodes ') and int(l[1].split()[2])<10000000
    masks=[list(map(int,s.split())) for s in l[2:]]
    assert sorted(u for u,rk in masks if rk==1)==[1<<i for i in range(49)]
    D={}
    def rank1bit(v):
        V=[(v>>(16*j))&65535 for j in range(16)];W=set(V)-{0}
        if len(W)!=1:return None
        return sum(1<<j for j,t in enumerate(V) if t),next(iter(W))
    for u,rk in masks:
        if rk!=2:continue
        X=xor_words(nat[i] for i in bits(u));ct['rank2']+=1
        L=[(X>>(16*j))&65535 for j in range(16)]
        bb=list(system_cols(L).values());aa=list(system_cols([sum(((z>>j)&1)<<i for i,z in enumerate(L)) for j in range(16)]).values())
        assert len(aa)==len(bb)==2
        for x,y in product((*aa,aa[0]^aa[1]),(*bb,bb[0]^bb[1])):
            if rank1bit(X^mat(x,y)) is None:continue
            v,k=quo(mat(x,y))
            if v:D.setdefault(v,set()).add((x,y,k))
    pa=dict(zip(A,B));pb=dict(zip(B,A))
    for v,U in D.items():
        for x,y,z in list(U):
            for h,k in ((x,y^pa.get(x,0)),(x^pb.get(y,0),y)):
                if not h or not k:continue
                q,t=quo(mat(h,k));assert q==v;U.add((h,k,t))
        u0=next(iter(U))[2];support=0
        for _,_,uu in U:support|=u0^uu
        ct['bucket',len(U),support.bit_count()]+=1
        if len(U)<3 or len(system_cols(C[i] for i in bits(support)))>support.bit_count()-1:continue
        for k in range(3,len(U)+1):
          for L in combinations(sorted(U),k):
            sp=0
            for _,_,z in L:sp|=z^L[0][2]
            if sp.bit_count()<k:continue
            for n_omit in range(k,sp.bit_count()+1):
             for omit in combinations(bits(sp),n_omit):
                if len(system_cols(C[i] for i in omit))>k-1:continue
                ct['eligible_omission_sets']+=1
                Q=(1<<k)-1;R={i:sum(((t[2]>>i)&1)<<j for j,t in enumerate(L)) for i in bits(sp)}
                mat0=[Q];rhs=[0]
                for i in omit:
                    if len(system_cols(mat0+[R[i]]))>len(mat0):mat0.append(R[i]);rhs.append(C[i])
                if len(mat0)!=k:continue
                x=solve_system(mat0,rhs,k)
                if x is None or not all(x):continue
                dx={i:xor_words(x[j] for j in bits(R[i])) for i in R}
                if {i for i in dx if dx[i]==C[i]}!=set(omit):continue
                def rr(x,y,z):
                    t=[0]*3;t[a]=x;t[b]=y;t[m]=z;return tuple(t)
                B0=[rr(h,l,z) for (h,l,_),z in zip(L,x)]
                for i,(h,l,c) in enumerate(zip(A,B,C)):
                    z=c^dx.get(i,0)
                    if z:B0.append(rr(h,l,z))
                assert len(B0)==49+k-n_omit<=49
                z=residual(B0,shape,goal)
                lift=member(system_cols(jacobian(B0,shape)),z)
                ct['binary',len(B0)]+=1;ct['mod4']+=lift
                out.append({'mode':m,'terms_mod2':B0,'compatible_mod4':lift,'omitted':omit})
                if lift:print('MOD4 COMPATIBLE',m,omit,flush=True)
def main(args):
    if args.nested:
        S=[x['terms_mod2'] for x in json.loads((H/f'strassen_nested_seed49_{args.nested}.json').read_text())]
    else:
        F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();assert len(F)==4000
        S=[[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]] for i in range(80)]
    for i,T in enumerate(S[args.begin:args.end],args.begin):
        assert len(T)==49 and xor_words(rank1(*x,shape) for x in T)==goal
        Q=H/(f'pair49_escape_single_preserve49_{i}.json' if not args.nested else f'strassen_nested_pair_preserve49_{args.nested}_{i}.json')
        if Q.exists():continue
        ct=Counter();out=[]
        for m in range(3):one_escape(T,m,ct,out)
        rec={'index':i,'counts':[[k,v] for k,v in ct.items()],'candidates':out}
        Q.write_text(json.dumps(rec,separators=(',',':'))+chr(10))
        print(i,dict(ct),'new',len(out),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--begin',type=int,default=0);p.add_argument('--end',type=int,default=80)
    p.add_argument('--nested',type=int,default=0)
    main(p.parse_args())
