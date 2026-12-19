"""Finite exact dyad fibers across the native/A255 boundary, with W and all outside products fixed."""
from binary312_small_rank_packets_complete6_replay import *
from binary312_A255_fixedW_sparse_mixed_tangent_sat import rel
from binary312_pair_dep import Quotient
from time import monotonic

def local(T,I,opt):
    P=[T[i]for i in I];d,V,K=compress(P);n=len(V)
    W=rel([x[2]for x in V],n);k=len(W);assert k==n-d[2]
    base=[outer(a,b,d[1])for a,b,c in V];D=defaultdict(list)
    for i,x in enumerate(base):
        m=sum((z>>i&1)<<j for j,z in enumerate(W))
        D[m].append(i)
    E=None
    def allowed(m):
        I0=D[m]
        vals=[]
        for x in chain((0,),E):
            z=x^base[I0[0]]
            for j in I0[1:]:
                if decode(z^base[j],d[1]) is None:break
            else:vals.append(z)
        return sorted(vals)
    if max(d[:2])>opt.maxdim:
        return dict(skipped=True,shape=d)
    E=[outer(a,b,d[1])for a in range(1,1<<d[0])for b in range(1,1<<d[1])]
    U={j:allowed(j)for j in D if j}
    B=[];S=Linear()
    for j in sorted(U,key=lambda j:(len(U[j]),j)):
        if S.push(j):B.append(j)
    assert len(B)==k
    M=Quotient(B);slow=defaultdict(list)
    for j,Q in U.items():
        a,b=M.reduce(j);assert not a
        if b.bit_count()>1:slow[b.bit_length()-1].append((b,set(Q)))
    ticks=0;seen=set();O=[];complete=True;start=monotonic();wins=0
    def rec(j,V0):
        nonlocal ticks,complete,wins
        if ticks>opt.cap or monotonic()-start>opt.seconds:complete=False;return
        if j==k:
            F=[0]*n
            for m,S in D.items():
                a,c=M.reduce(m);assert not a
                z=0
                for t in bits(c):z^=V0[t]
                for i in S:F[i]=z^base[i]
            key=tuple(F)
            if key in seen:return
            seen.add(key)
            Y=[]
            for g,(Y0,state)in enumerate(zip(F,V)):
                if not Y0:continue
                a,b=decode(Y0,d[1]);Y.append((g,(a,b,state[2])))
            assert exact(list(t for g,t in Y))==exact(V)
            Z=expand([t for g,t in Y],K)
            updates=list(zip([I[g]for g,t in Y],Z))
            if len(Z)<n:wins+=1
            if len(O)<opt.save or len(Z)<n:O.append(dict(slots=I,updated=updates,products=len(Z),point=[hex(x)for x in V0]))
            return
        for z in U[B[j]]:
            ticks+=1
            for a,L in slow.get(j,()):
                s=z
                for b in bits(a^(1<<j)):s^=V0[b]
                if s not in L:break
            else:rec(j+1,V0+[z])
            if not complete:return
    rec(0,[])
    return dict(shape=d,slot_count=n,W_kernel=k,domains={str(i):len(x)for i,x in U.items()},pivots=B,ticks=ticks,solutions=len(seen),completed=complete,wins=wins,samples=O)
def run(opt):
    T=load_all()[0];assert exact(T)==target
    Q={}
    for k in (6,8,12):
        path=Path(f'binary312_A255_fixedW_sparse_mixed_tangent_{k}_result.json')
        X=json.loads(path.read_bytes())
        for z in X['models']:Q[tuple(z['slots'])]=z['quad_nonzero']
    O=[];allsets=set();R=[]
    for I,v in sorted(Q.items(),key=lambda z:(len(z[0]),z[1])):
        x=local(T,list(I),opt)
        print(I,{k:v for k,v in x.items()if k!='samples'},flush=True)
        for t in x.get('samples',[]):
            W=dict(t['updated']);A=[W.get(i,z) if i not in I or i in W else (0,0,0) for i,z in enumerate(T)]
            assert exact(A)==target
            z=sorted(reduce(A));k=tuple(z)
            if k in allsets:continue
            allsets.add(k)
            if len(z)<313:print('FOUND RANK',len(z),flush=True)
            R.append(dict(slotset=I,rank=len(z),scheme=A))
        O.append(dict(slots=I,result=x))
        opt.output.write_text(json.dumps(dict(packet_results=O,global_seeds=R),separators=(',',':'))+'\n')
        if any(q['rank']<313 for q in R):return
if __name__=='__main__':
    from itertools import chain
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--seconds',type=int,default=10);P.add_argument('--cap',type=int,default=2500000);P.add_argument('--maxdim',type=int,default=9);P.add_argument('--save',type=int,default=250)
    run(P.parse_args())
