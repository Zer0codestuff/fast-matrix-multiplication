from binary312_patch_relations import *
from binary312_all_pair_segre import Linear

class Quotient:
    def __init__(self,U):
        E={}
        for j,c in enumerate(U):
            q=1<<j
            while c:
                i=c.bit_length()-1
                row=E.get(i)
                if row is None:E[i]=(c,q);break
                c^=row[0];q^=row[1]
            else:raise ValueError((j,'dependent baseline'))
        self.E=E;self.cache= {}
    def reduce(self,u):
        if u in self.cache:return self.cache[u]
        c=u;q=r=0
        while c:
            i=c.bit_length()-1
            row=self.E.get(i)
            if row is None:c^=1<<i;r^=1<<i
            else:c^=row[0];q^=row[1]
        z=r,q;self.cache[u]=z;return z

def pair(T,h):
    return outer(T[(h+1)%3],T[(h+2)%3],D[(h+2)%3])
def check(Q,T,cap=0):
    before=set(T)
    E=set(Q);dels=sorted(T.index(t) for t in before-E);more=sorted(E-before)
    mask=sum(1<<j for j in dels)
    for h in range(3):
        V={};S={}
        for j,z in enumerate(more):
            r,t=QS[h].reduce(pair(z,h))
            u=(r<<len(T))|(t&mask);v=1<<j
            while u:
                m=u.bit_length()-1
                row=V.get(m)
                if row is None:V[m]=(u,v);break
                u^=row[0];v^=row[1]
            else:
                # Replay relation explicitly against every full ambient pair coefficient.
                p=0
                for l in bits(v):p^=pair(more[l],h)
                rem,W=QS[h].reduce(p)
                assert rem==0 and not W&mask
                K=list(more[k]for k in bits(v))+[T[i] for i in bits(W)]
                assert K
                P0=K[0]
                O=list(E-set(K))
                for rest in K[1:]:
                    c=list(rest);c[h]^=P0[h]
                    if all(c):O.append(tuple(c))
                U=reduce(O)
                assert len(U)<len(E)
                return h,K,U
    return None

if __name__=='__main__':
    A=load_all()[0];QS=[Quotient([pair(t,h) for t in A]) for h in range(3)]
    class O:depth=4
    _,_,F,_,_=initial(A,O)
    known=set(A[:275]);Y=[];maxsupport=0
    for p in F:
        K=check(known|p,A)
        if K is not None:
            h,relation,U=K;assert exact(U)==target
            Y.append(dict(h=h,dependent=relation,min_decomposition=sorted(U)))
            print('PAIR DEP',h,len(relation),len(U),flush=True)
    print('checked',len(F),'wins',len(Y),flush=True)
    Path('binary312_pair_dep_patch_result.json').write_text(json.dumps(dict(checked=len(F),winning=Y),indent=2))
