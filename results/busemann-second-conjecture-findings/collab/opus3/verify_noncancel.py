"""Independent scalar check (mpmath-free, exact distances only): two different points a1,a2 on L=S(c,r)
whose metric midpoints with the same b in L lie on the SAME ray from c. Space: THREE-BALLS.md metric on R^3."""
import math, random, time
V=[(math.cos(k*2*math.pi/3),math.sin(k*2*math.pi/3)) for k in range(3)]
ph=lambda t: min(1.,max(0.,(t+.75)/.5))
def d(p,q):
    s=math.dist(p,q)/10
    for v in V:
        ep=v[0]*p[1]+v[1]*p[2]; eq=v[0]*q[1]+v[1]*q[2]
        for e in (1,-1): s+=abs(ph(ep+e*p[0])-ph(eq+e*q[0]))
    return s
add=lambda o,t,u:[o[i]+t*u[i] for i in range(3)]
def at(o,u,r):
    lo,hi=0.,1.
    while d(o,add(o,hi,u))<r: hi*=2
    for _ in range(200):
        m=(lo+hi)/2
        if d(o,add(o,m,u))<r: lo=m
        else: hi=m
    return add(o,hi,u)
rnd=random.Random(5); t0=time.time(); hits=[]; n=0
while time.time()-t0<25 and len(hits)<3:
    n+=1
    c=[rnd.uniform(-1,1) for _ in range(3)]; r=rnd.uniform(.2,3); u=[rnd.gauss(0,1) for _ in range(3)]
    e=10**rnd.uniform(-2,-.3); m=at(c,u,r); b=at(c,[x+e*rnd.gauss(0,1) for x in u],r)
    if not 1e-4<d(m,b)<r/4: continue
    ray=[m[i]-c[i] for i in range(3)]
    def a_of(s):
        q=add(c,s,ray); return q,at(q,[q[i]-b[i] for i in range(3)],d(q,b))
    g=lambda s:d(c,a_of(s)[1])-r
    S=[.5+k*.0125 for k in range(81)]; vals=[g(s) for s in S]; roots=[]
    for k in range(80):
        if vals[k]*vals[k+1]<0:
            lo,hi,gl=S[k],S[k+1],vals[k]
            for _ in range(100):
                h=(lo+hi)/2
                if g(h)*gl>0: lo=h
                else: hi=h
            roots.append((lo+hi)/2)
    if len(roots)>1 and max(roots)-min(roots)>.01: hits.append((c,r,m,b,roots))
print("samples",n,"hits",len(hits))
for c,r,m,b,R in hits:
    ray=[m[i]-c[i] for i in range(3)]; pts=[]
    for s in R:
        q=add(c,s,ray); a=at(q,[q[i]-b[i] for i in range(3)],d(q,b)); pts.append(a)
        print(f"  s={s:.6f} |a|-r={d(c,a)-r:+.1e} d(a,q)-d(q,b)={d(a,q)-d(q,b):+.1e} d(a,b)-2d(q,b)={d(a,b)-2*d(q,b):+.1e}")
    print(f"  r={r:.3f} d(m,b)/r={d(m,b)/r:.3f} d(a_first,a_last)={d(pts[0],pts[-1]):.4f}")
assert hits
