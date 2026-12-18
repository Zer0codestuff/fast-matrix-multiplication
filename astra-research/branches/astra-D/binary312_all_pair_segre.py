"""Enumerate every Segre line in a paired column space, by the first nonzero row."""
from binary312_trade_census import *
from binary312_patch_relations import apply, reduce, outer, decode

class Linear:
    def __init__(self,r=(),n=None):
        self.p={} if n is None else n.p.copy()
        for v in r:self.push(v)
    def push(self,u):
        while u:
            i=u.bit_length()-1
            q=self.p.get(i)
            if q is None:self.p[i]=u;return True
            u^=q
        return False
    def null(self,n):
        if len(self.p)==n:return
        for j in range(n):
            if j in self.p:continue
            u=1<<j
            for i,v in sorted(self.p.items()):u^=((u&v).bit_count()%2)<<i
            yield u

def span(K):
    x=0
    yield x
    for j in range(1,1<<len(K)):
        x^=K[(j&-j).bit_length()-1];yield x

def all_segre(T,h):
    a,b=(h+1)%3,(h+2)%3;n=len(T)
    W=[outer(t[a],t[b],D[b]) for t in T]
    if len(Linear(W).p)!=n:raise RuntimeError('dependent pair vectors')
    R=[[0]*D[b] for _ in range(D[a])]
    for k,t in enumerate(T):
        for i,j in product(bits(t[a]),bits(t[b])):R[i][j]^=1<<k
    I=sorted(range(D[a]),key=lambda i:(len(Linear(R[i]).p),sum(x!=0 for x in R[i]),i))
    P=Linear();rows=[];ans={}
    for i in I:
        if len(P.p)==n:break
        Vi=[]
        for x in P.null(n):
            Vi.append(sum(((x&R[i][j]).bit_count()%2)<<j for j in range(D[b])))
        S=list(Linear(Vi).p.values())
        m=0;m2=0
        K0=Linear(n=P)
        for v in R[i]:K0.push(v)
        for y in span(S):
            if not y:continue
            pivot=(y&-y).bit_length()-1
            mark=R[i][pivot]
            K=Linear(n=P)
            for x in I:
                if x!=i and len(K.p)==n:break
                for j,u in enumerate(R[x]):
                    if j==pivot:continue
                    K.push(u^(R[x][pivot] if y>>j&1 else 0))
            if len(K.p)==n:continue
            m+=1;m2=max(m2,n-len(K.p))
            for z in span(list(K.null(n))):
                if not((z&mark).bit_count()&1):continue
                q=0
                for j in bits(z):q^=W[j]
                u,w=decode(q,D[b]);assert w==y and u>>i&1
                assert z not in ans
                ans[z]=(u,w)
        rows.append((i,len(S),m,m2))
        P=K0
    return ans,rows

def main(opt):
    A=load_all()[0];P=A[275:]+[A[i]for i in opt.anchors]
    store=[];extras=set();status=[]
    for h in range(3):
        try: Q,rows=all_segre(P,h)
        except RuntimeError as err:status.append([h,str(err)]);continue
        profile=Counter(z.bit_count() for z in Q)
        print(h,'dim',len(P),'total',len(Q),'profile',sorted(profile.items()),'sum v upper',sum(2**d-1 for i,d,m,m2 in rows),flush=True)
        for z,(u,v) in Q.items():
            slot=list(bits(z))
            if len(slot)==1:continue
            for g in slot:
                K=apply(P,slot,h,(u,v),g)
                E=reduce([t for j,t in enumerate(P) if j not in slot]+K)
                if len(E)<len(P):
                    assert exact(E)==exact(P)
                    print('PATCH IMPROVEMENT',h,slot,g,len(E),flush=True)
                    name=opt.output.with_name(opt.output.stem+'_WIN.json')
                    name.write_text(json.dumps(dict(h=h,slot=slot,g=g,known_anchors=opt.anchors,new=sorted(E)),indent=2))
                extras.update(K)
        store.append(dict(axis=h,profile=sorted(profile.items()),row_trials=rows,all_segre=[[hex(z),u,v]for z,(u,v) in sorted(Q.items())]))
    opt.output.write_text(json.dumps(dict(anchors=opt.anchors,axis=store,failures=status,new_pool=sorted(t for t in extras|set(P) if all(t))),indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('--anchors',type=int,nargs='*',default=[]);main(p.parse_args())
