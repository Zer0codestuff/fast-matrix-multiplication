from binary312_all_pair_segre import *
import binary312_pair_dep as Dep

def comp_of(C,n):
    eg=[set()for _ in range(n)]
    for v in C:
        K=list(bits(v))
        for j in K[1:]:
            eg[K[0]].add(j);eg[j].add(K[0])
    S=set(range(n));R=[]
    while S:
        j=min(S);S.remove(j);Q=[j]
        for x in Q:
            k=eg[x]&S;S-=k;Q.extend(sorted(k))
        R.append(sorted(Q))
    return R

def build(U,V,h,columns,slots):
    def tr(c):
        return sum(1<<slots[j]for j in bits(c))
    H={}
    for i,c in enumerate(U):
        z=tr(c);p=1<<i
        while z:
            j=z.bit_length()-1
            q=H.get(j)
            if q is None:H[j]=(z,p);break
            z^=q[0];p^=q[1]
        else:raise ValueError('bad chosen basis')
    W=[0]*len(U)
    for j,w in enumerate(V):
        z=sum(((v>>j)&1)<<i for i,v in enumerate(columns));p=0
        while z:
            j=z.bit_length()-1
            t=H.get(j);assert t is not None
            z^=t[0];p^=t[1]
        for i in bits(p):W[i]|=1<<j
    return W

def one(h,limit,prefix):
    A=load_all()[0];n=len(A)
    V0={}
    for row in Path(f'{prefix}_{h}.txt').read_text().splitlines():
        p,q,*pieces=map(int,row.split());z=sum(x<<(64*j)for j,x in enumerate(pieces))
        V0[z]=p,q
    assert len(V0)>=n
    S=comp_of(V0,n)
    ans=[];hits=[]
    for I in sorted(S,key=len,reverse=True):
        if len(I)==1:continue
        L={i:j for j,i in enumerate(I)}
        def tr(c):
            return sum(1<<L[j]for j in bits(c))
        mids=[c for c in V0 if c.bit_length()-1 in L]
        U=[tr(c)for c in mids]
        rhs=[sum(((A[i][h]>>j)&1)<<k for k,i in enumerate(I))for j in range(D[h])]
        K=list(Linear(rhs).null(len(I)))
        print('component',h,len(I),len(U),'dual',len(K),flush=True)
        record=dict(size=len(I),dyads=len(U),dual_dim=len(K),original_slots=I)
        if len(K)>limit:
            record.update(status='not tested');ans.append(record);continue
        passed=0
        for z in span(K):
            if not z:continue
            R=Linear();chosen=[]
            for j,u in enumerate(U):
                if not((z&u).bit_count()%2) and R.push(u):chosen.append(mids[j])
            if len(chosen)<len(I)-1:continue
            passed+=1
            if len(hits)>8:continue
            B=build(chosen,list(range(D[h])),h,[A[i][h]for i in I],L)
            F=[A[i]for i in range(n)if i not in L]
            to_add=[]
            for i,c in enumerate(chosen):
                w=V0[c];q=[0,0,0]
                q[(h+1)%3],q[(h+2)%3]=w;q[h]=B[i]
                if all(q):to_add.append(tuple(q))
            F+=to_add
            assert len(F)<n and exact(F)==target
            hits.append(dict(axis=h,one_component=I,functional=z,remaining_dyads=chosen,replaced=to_add,scheme=F))
        record.update(status='exact',passes=passed);ans.append(record)
    return dict(axis=h,segres=len(V0),axis_nontriv_components=ans,winning=hits)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('--axes',nargs='+',type=int,default=[0,1,2]);p.add_argument('--limit',type=int,default=22);p.add_argument('--prefix',default='binary312_all_pair_segre_global')
    opt=p.parse_args()
    X=[one(h,opt.limit,opt.prefix)for h in opt.axes]
    opt.output.write_text(json.dumps(X,indent=2)+'\n')
