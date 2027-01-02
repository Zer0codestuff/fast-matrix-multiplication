"""Falsification check of the sphere-combing bound used in result.md, Theorem A, step 1.

For x,y on L=S(o,r), z on the geodesic [x,y], P = radial projection to L:
    d(P(z),x) <= 2 d(z,x)  and  d(P(z),y) <= 2 d(z,y).
Test space: the straight affine G-space of THREE-BALLS.md (not CAT(0), triple balls
disconnected), where geodesics are affine segments. A violation would refute step 1;
passing is only a sanity check, the proof is the triangle inequality.
"""
import numpy as np
rng=np.random.default_rng(0)
V=np.array([[np.cos(a),np.sin(a)] for a in (0,2*np.pi/3,4*np.pi/3)])
phi=lambda t: np.clip((t+.75)/.5,0,1)
def feats(p):
    e=V@p[1:3]
    return np.concatenate([phi(e+p[0]),phi(e-p[0])])
def d(p,q): return np.linalg.norm(p-q)/10+np.abs(feats(p)-feats(q)).sum()
def radial(o,u,r):            # point at distance r from o along direction u (bisection)
    lo,hi=0.,1.
    while d(o,o+hi*u)<r: hi*=2
    for _ in range(80):
        m=(lo+hi)/2
        lo,hi=(m,hi) if d(o,o+m*u)<r else (lo,m)
    return o+(lo+hi)/2*u
worst=0.;n=0
for _ in range(6000):
    o=rng.uniform(-1,1,3); r=10**rng.uniform(-1.5,.5)
    u=rng.normal(size=3); w=u+10**rng.uniform(-3,0)*rng.normal(size=3)
    x,y=radial(o,u,r),radial(o,w,r)
    if not 1e-6<d(x,y)<r/2: continue
    for t in rng.uniform(.02,.98,4):
        z=(1-t)*x+t*y
        Pz=radial(o,z-o,r)
        worst=max(worst,d(Pz,x)/d(z,x),d(Pz,y)/d(z,y)); n+=1
print(f"tests={n} worst ratio={worst:.6f} (bound 2)")
assert worst<=2+1e-6
