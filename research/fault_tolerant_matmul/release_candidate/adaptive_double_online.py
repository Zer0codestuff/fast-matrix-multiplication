"""Reference adaptive two-fault decoder over the noncryptographic arithmetic field F_(2^61-1)."""
from adaptive_double import P,H,C,W,n,group,mass,candidates,expanded,observe,used,choose
from verify import U,V,D,states,sign_normal
import itertools,json,random
N=len(C);core=313
def weights(lam):
    return [pow(lam,i,P) for i in range(7)],[pow(lam,7*k,P) for k in range(9)]
def projected(lam):
    vals=[pow(lam,j,P) for j in range(63)]
    return [sum(c*v for c,v in zip(w,vals))%P for w in states]+[0,0]
def plan(s):
    assert any(s)
    maybe=None
    for i,(a,b) in enumerate(C):
        if (b*s[0]-a*s[1])%P==0:
            mag=(s[0]*pow(a,-1,P) if a else s[1]*pow(b,-1,P))%P
            assert maybe is None;maybe=(i,i,mag,0)
    cs=list(candidates(s))
    for lam in range(2,P):
        vs=projected(lam);obs={};memo={};groups={}
        for c in cs:
            val=observe(c,vs)
            if val in obs:
                old=obs[val]
                if val not in memo:memo[val]=expanded(old);groups[val]=[used(old)]
                if expanded(c)!=memo[val]:break
                groups[val].append(used(c))
            else: obs[val]=c
        else:return maybe,lam,vs,obs,groups
    raise AssertionError('Too many polynomial roots')
def correct(A,B,mul):
    def lin(cs,xs):return sum(c*x for c,x in zip(cs,xs))%P
    def orig(j):return mul(lin(U[j],A),lin(V[j],B))
    products=[orig(j) for j in range(core)]
    out=[lin([w[k] for w in W],products) for k in range(63)]
    def q(h):
        a,b=h
        ref=sum(mul(lin(a,A[j::7]),lin(b,B[9*j:9*j+9])) for j in range(7))%P
        pred=lin([x*y for y in b for x in a],out)
        return (pred-ref)%P
    s=tuple(q(h) for h in H)
    if not any(s):fix=[0]*63
    else:
        single,lam,vs,obs,groups=plan(s);measured=q(weights(lam));other=obs.get(measured)
        if single is None:
            assert other is not None
            fix=expanded(other)
        else:
            ss=observe(single,vs);fix=expanded(single)
            if other is not None and measured!=ss:
                g=single[0];new=expanded(other)
                assert new!=fix
                if g<n:
                    assert g not in used(other) and all(g not in e for e in groups.get(measured,()))
                    if all(orig(j)==products[j] for j in group[g]):fix=new
                else:
                    sc,cover=choose(groups.get(measured,[used(other)]));assert 1<=sc<=3
                    if any(orig(j)!=products[j] for i in cover for j in group[i]):fix=new
    return [(out[k*7+i]-fix[k*7+i])%P for i in range(7) for k in range(9)]
def exercise():
    r=random.Random(938228);A=[r.randrange(50) for x in range(49)];B=[r.randrange(50) for x in range(63)]
    C0=[sum(A[7*i+j]*B[9*j+k] for j in range(7))%P for i in range(7) for k in range(9)]
    cases=[{}, {0:7,12:11}, {315:3,321:15}, {315:3,319:15}, {0:5,317:7}]
    # Deliberately spoof an innocent two-fault explanation in the adaptive third
    # query. Exercise the uniquely triply represented main direction and a
    # failed-prefix-check hypothesis whose alternative group costs three.
    g=next(i for i,j in enumerate(group) if len(j)==3)
    known=group[g][-1];error=7
    s=tuple(v*next(x for x in W[known] if x)*error%P for v in C[g])
    single,lam,vs,obs,groups=plan(s);sv=observe(single,vs)
    alt=next(t for t in obs if t!=sv)
    cases.append({known:error,327:(sv-alt)%P})
    s=(1,0);single,lam,vs,obs,groups=plan(s);sv=observe(single,vs)
    alt=next(t for t,c in obs.items() if t!=sv and choose(groups.get(t,[used(c)]))[0]==3)
    cases.append({313:P-1,327:(sv-alt)%P})
    costs=[]
    for f in cases:
        count=[0]
        def product(a,b):
            j=count[0];count[0]+=1
            return (a*b+f.get(j,0))%P
        assert correct(A,B,product)==C0
        costs.append(count[0])
    assert min(costs)==327 and max(costs)==337
    return dict(p=P,complete_cases=len(costs),multiplication_counts=costs,both_spoof_cases=costs[-2:])
if __name__=='__main__':print(json.dumps(exercise(),indent=2))
