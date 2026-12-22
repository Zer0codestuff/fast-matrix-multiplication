"""Exact asymmetric chart checks with sV not contained in X."""
from itertools import product
from random import Random
from collections import defaultdict
import json

class K:
    def __init__(self,p):
        self.p=p
        self.one=(1,0,0,0)
        self.zero=(0,0,0,0)
        self.u=(0,1,0,0)
        self.all=list(product(range(p),repeat=4))
        for low in product(range(p),repeat=4):
            if low[0] and self.irred(low):
                self.low=low;break
        else: raise AssertionError
    def irred(self,f):
        p=self.p
        for d in (1,2):
            for g in product(range(p),repeat=d):
                v=[*f,1]
                for i in range(4,d-1,-1):
                    for j in range(d):v[i-d+j]=(v[i-d+j]-v[i]*g[j])%p
                if not any(v[:d]):return False
        return True
    def A(self,*xs):
        return tuple(sum(a)%self.p for a in zip(*xs))
    def C(self,a,c):
        return tuple(x*c%self.p for x in a)
    def S(self,a,b):return self.A(a,self.C(b,-1))
    def M(self,a,b):
        v=[0]*7
        for i,j in product(range(4),repeat=2):v[i+j]+=a[i]*b[j]
        for i in (6,5,4):
            for j,x in enumerate(self.low):v[i-4+j]-=v[i]*x
        return tuple(x%self.p for x in v[:4])
    def pi(self,a):return sum(a[:3])%self.p
    def J(self,c):return(c%self.p,0,0,0)

def replay(p):
    K0=K(p)
    A,S,M,C=K0.A,K0.S,K0.M,K0.C
    U=K0.u
    V=[(a,b,0,0) for a,b in product(range(p),repeat=2)]
    X=[(a,b,0,d) for a,b,d in product(range(p),repeat=3)]
    Hs=[u for u in K0.all if K0.pi(u)==0]
    assert M(U,U) not in X
    assert all(K0.pi(M(U,v))==K0.pi(v) for v in V)
    def h(v):
        return C(M(v,v),-pow(2,-1,p)) if p!=2 else C(U,v[0]*v[1])
    rng=Random(285+p)
    triples=0
    gate_checks=0
    for _ in range(36):
        x0=(0,0,rng.randrange(p),0)
        xc=(0,0,0,rng.randrange(1,p))
        # Steer s=U,r=1 for all sampled types. No RR bank-size assumption.
        t=rng.randrange(p)
        alpha=A(K0.J(K0.pi(xc)-t),rng.choice(Hs))
        bc=rng.choice(K0.all)
        line={}
        point={}
        local={}
        for u in V:
            au=A(alpha,M(U,u)); xu=A(xc,u)
            bu=A(S(bc,M(M(U,xc),u)),M(U,h(u)))
            av=A(x0,au); b=S(bu,M(av,x0))
            x=A(x0,xu); y=A(bu,M(av,xu))
            line[u]=(av,b);point[u]=(x,y);local[u]=(au,xu,bu)
            assert y==A(M(av,x),b)
            assert (K0.pi(xu)-K0.pi(au))%p==t
        for v in V: # v=0 also verifies the canonical shared factor row.
            av,xv,bv=local[v]
            H=S(av,K0.J(K0.pi(xv)-t))
            assert K0.pi(H)==0
            for u in V:
                au,xu,bu=local[u]; uv=S(u,v)
                ball_delta=A(C(M(M(U,xc),uv),-1),M(U,S(h(u),h(v))))
                mu=K0.pi(au)
                Hdelta=A(M(U,uv),S(K0.J(K0.pi(xv)-t),K0.J(mu)))
                at=A(x0,K0.J(mu),H,Hdelta)
                bt=S(A(bv,ball_delta),M(at,x0))
                assert (at,bt)==line[u]
                beta=A(bv,ball_delta,M(A(K0.J(K0.pi(xv)-t),M(U,uv)),xu))
                assert (A(x0,xu),A(beta,M(A(x0,H),xu)))==point[u]
                gate_checks+=2
                for z in V:
                    az,xz,bz=local[z]
                    sigma=(t+K0.pi(S(z,u)))%p
                    e=A(M(S(point[z][0],x0),S(az,au)),S(bz,bu))
                    assert e==M(U,A(M(S(z,u),z),S(h(z),h(u))))
                    bank_shift=A(M(U,uv),S(K0.J(K0.pi(xv)-t),K0.J(K0.pi(xz)-sigma)))
                    bank_alpha=A(H,bank_shift,K0.J(K0.pi(xz)-sigma))
                    assert bank_alpha==au and A(bv,ball_delta)==bu
                    assert point[z][1]==A(e,M(line[u][0],point[z][0]),line[u][1])
                    triples+=1
        w=p+1
        for v in V:
            coeff=defaultdict(int)
            def value(i,l):return (i[0]*l+i[1])%p
            for l in range(w-1):
                for u,z in itproduct(V,V):
                    if value(u,l)==value(z,l)==value(v,l):
                        coeff[line[u],l,point[z],l]+=1
            L=[(v,w-1,1)]
            R=[(v,w-1,-1)]
            for u in V:
                if u==v:continue
                for l in range(w-1):
                    if value(u,l)==value(v,l):
                        L.append((u,l,1));R.append((u,l,1))
            for (u,l,sg),(z,ll,ss) in itproduct(L,R):
                coeff[line[u],l,point[z],ll]-=sg*ss
            for l in range(w):
                assert coeff[line[v],l,point[v],l]==1
            for (li,l,pt,ll),c in coeff.items():
                uu=next(u for u in V if line[u]==li)
                zz=next(z for z in V if point[z]==pt)
                if uu==zz:
                    assert c==int(uu==v and l==ll)
                else:
                    assert c in {-1,0,1}
    return {'p':p,'order':p**4,'crossing_shift_checks':triples,
            'pregate_readbacks':gate_checks,'sV_outside_X':True}

itproduct=product
print(json.dumps({'status':'PASS','rows':[replay(p) for p in (2,3)]},indent=2))
