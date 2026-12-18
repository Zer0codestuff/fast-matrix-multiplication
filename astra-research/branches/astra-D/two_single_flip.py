"""Close the only 2-single prefixes that could pay the Wells modulo-3 debt in 11 flips."""
from next_double_flip import *
from fractions import Fraction as F

def init():
    d,r,ring,l,h=read('../../../.local/ref/matmul/7x7x9_m313_Q.json')
    T=[]
    for w,*fs in r:
        gs=[]
        for f in fs:
            a,b=primitive(f);gs.append(a);w*=b
        T.append((w,tuple(gs)))
    return h,T

def share(T,q,i,j):return T[i][1][q]==T[j][1][q]
def pair_list(T):
    P=[]
    for s in range(3):
        q=collections.defaultdict(list)
        for i,(_,a) in enumerate(T):q[a[s]].append(i)
        P.extend((s,i,j) for g in q.values() for i,j in itertools.combinations(g,2))
    return P

def setup(T,first):
    s,i,j=first
    v,w=(s+1)%3,(s+2)%3
    assert share(T,s,i,j)
    a,b=T[i][1][v],T[j][1][v]
    c,d=T[j][1][w],T[i][1][w]
    eta=-T[i][0]/T[j][0]
    return v,w,a,b,c,d,eta
def exact(T,first,t):
    _,i,j=first
    v,w,a,b,c,d,eta=setup(T,first)
    x,sx=primitive(sumv(a,b,t));z,sz=primitive(sumv(c,d,eta*t))
    assert sx and sz
    N=[];changed={(i,v):x,(j,w):z}; weight={i:sx,j:sz}
    for l,(k,a) in enumerate(T):N.append((k*weight.get(l,1),tuple(changed.get((l,q),a[q]) for q in range(3))))
    assert N!=T
    return N
def props(T,first,t):
    s,i,j=first
    v,w,a,b,c,d,eta=setup(T,first);e,u=unit(eta);h,x=unit(t)
    return int(possible(a,b,h,x)[1])+int(possible(c,d,h+e,x*u%3)[1])
def events(T,first):
    v,w,a,b,c,d,eta=setup(T,first);res=set()
    for _,f in T:
        t=relate(a,b,f[v]);u=relate(c,d,f[w])
        if t:res.add(t)
        if u:res.add(u/eta)
    return res

def approximate(T,first):
    _,i,j=first;v,w,a,b,c,d,eta=setup(T,first);e,u=unit(eta)
    r0,r1=sorted({0,-e})[0],sorted({0,-e})[-1]
    probes={r0-1,r0,r1,r1+1}|({r0+1} if r0+1<r1 else set())
    out=[]
    for h,z in itertools.product(probes,(1,2)):
        A,g1=possible(a,b,h,z);B,g2=possible(c,d,h+e,u*z%3)
        if int(g1)+int(g2)!=1:continue
        for x,y in itertools.product(A,B):out.append({(i,v):x,(j,w):y})
    return out
def eligibility(T,P,updates={}):
    mod={(i,k):c for i,(_,f) in enumerate(T) for k,c0 in enumerate(f) for c in [line_mod(c0)]}
    mod.update(updates)
    return [(s,i,j) for s,i,j in P if all(mod[i,q]==mod[j,q] for q in range(3) if q!=s)]
def persistent(T,up):
    return [p for p in pair_list(T) if (p[1],p[0]) not in up and (p[2],p[0]) not in up]
def overestimate(T,first):
    hits=set();weights=[]
    for U in approximate(T,first):hits.update(eligibility(T,persistent(T,U),U))
    for t in events(T,first):
        if props(T,first,t)==1:
            V=exact(T,first,t);L=eligibility(V,pair_list(V))
            if L:weights.append((str(t),L))
    return sorted(hits),weights

def rank_formula(cols):
    A={}
    for col in cols:
        R={i:F(x) for i,x in col}
        while R:
            p=min(R);a=R[p]
            if p not in A:
                A[p]={i:x/a for i,x in R.items()};break
            y=A[p]
            for i,c in y.items():
                v=R.get(i,0)-a*c
                if v:R[i]=v
                else:R.pop(i,None)
    return len(A)

def main():
    H,T=init();R=json.loads(Path('next_double_flip_result.json').read_text())['details']
    original={(0,65,117),(2,10,304)};mystery=[];checked=[]
    sing=[tuple(r['first']) for r in R if r['candidates_second_single_persistent'] or r['candidates_second_single_events']]
    # For distinct original pairs the moved V lines cannot meet, since their two planes intersect trivially.
    X=[T[i][1][1] for i in [65,117,10,304]];assert rank_formula(X)==4
    for A,B in itertools.permutations(original):
     for i,j in [(A[1],A[2]),(A[2],A[1])]:
      for k,l in [(B[1],B[2]),(B[2],B[1])]:
        a=(A[0],i,j);b=(B[0],k,l)
        UA,UB=approximate(T,a),approximate(T,b);assert UA and UB
        pa=[t for t in events(T,a) if props(T,a,t)==1]
        pb=[t for t in events(T,b) if props(T,b,t)==1]
        hits=set()
        for u,v in itertools.product(UA,UB):hits.update(eligibility(T,persistent(T,u|v),u|v))
        for t in pa:
            V=exact(T,a,t)
            # Other pair's moving lines cannot newly meet the first pair's moving line (rank formula above)
            # and any surviving exact contact with a static direction is reenumerated by overestimate.
            u,v=overestimate(V,b);hits.update(u)
            for _,p in v:hits.update(p)
        for t in pb:
            V=exact(T,b,t)
            u,v=overestimate(V,a);hits.update(u)
            for _,p in v:hits.update(p)
        checked.append((a,b,sorted(hits)))
    for a in sing:
        for t in events(T,a):
            if props(T,a,t)!=1:continue
            V=exact(T,a,t)
            olda=(a[0],*sorted(a[1:]))
            for s,i,j in pair_list(V):
                if (s,i,j) in original:continue
                q=V[i][1];r=V[j][1]
                if not any(line_mod(q[k])==line_mod(r[k]) for k in range(3) if k!=s):continue
                for x,y in [(i,j),(j,i)]:
                    k=(s,x,y);u,v=overestimate(V,k);mystery.append((a,str(t),k,u,v))
    out=dict(infile=H,previous_first_90='next_double_flip_result.json',common_moving_V_planes_rank=4,
             disjoint_prefixes=checked,event_exception_prefixes=mystery,
             any_double_disjoint=any(a[-1] for a in checked),any_double_event=any(a[-1] or a[-2] for a in mystery))
    with Path('two_single_flip_result.json').open('x') as q:json.dump(out,q,indent=2);q.write('\n')
    print(json.dumps({k:v for k,v in out.items() if not isinstance(v,list)}))
if __name__=='__main__':main()
