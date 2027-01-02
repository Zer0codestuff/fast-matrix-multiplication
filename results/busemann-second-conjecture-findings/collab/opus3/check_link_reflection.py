"""Is the candidate reflection on L=S(c,r) well defined?  b -> R_q(b), q on ray c->m, d(c,R_q b)=r.
Counts solutions q=c+s(m-c), s>0, for b NEAR m, in the straight affine G-space of THREE-BALLS.md (R^3).
A second solution near s=1 refutes uniqueness. Roots are refined by bisection and re-checked."""
import numpy as np, time
rng=np.random.default_rng(1); T0=time.time()
V=np.array([[np.cos(a),np.sin(a)] for a in (0,2*np.pi/3,4*np.pi/3)])
phi=lambda t: np.clip((t+.75)/.5,0,1)
def feats(p):
    e=p[...,1:3]@V.T; x=p[...,:1]
    return np.concatenate([phi(e+x),phi(e-x)],-1)
def d(p,q): return np.linalg.norm(p-q,axis=-1)/10+np.abs(feats(p)-feats(q)).sum(-1)
def along(o,u,r):             # o+t*u at distance r from o, vectorised bisection (distance is monotone on rays)
    lo=np.zeros(u.shape[0]); hi=10*r/np.linalg.norm(u,axis=-1)*1.0001
    for _ in range(60):
        m=(lo+hi)/2; c=d(o,o+m[:,None]*u)<r; lo=np.where(c,m,lo); hi=np.where(c,hi,m)
    return o+((lo+hi)/2)[:,None]*u
def G(c,m,b,s,r):             # d(c,R_q b)-r
    q=c+s[:,None]*(m-c); B=np.broadcast_to(b,q.shape)
    return d(np.broadcast_to(c,q.shape),along(q,q-B,d(q,B)))-r
found=[];n=0
while time.time()-T0<40 and n<6000:
    c=rng.uniform(-1,1,3); r=rng.uniform(.2,3); u=rng.normal(size=3); w=u+10**rng.uniform(-2,-.3)*rng.normal(size=3)
    m,b=along(np.stack([c,c]),np.stack([u,w]),r); n+=1
    db=float(d(m,b))
    if not 1e-4<db<r/4: continue
    s=np.linspace(.3,1.7,401); g=G(c,m,b,s,r)
    idx=np.nonzero(g[:-1]*g[1:]<0)[0]
    if len(idx)>=2:
        roots=[]
        for i in idx:
            a,e=s[i],s[i+1]; ga=g[i]
            for _ in range(50):
                h=(a+e)/2; gh=G(c,m,b,np.array([h]),r)[0]
                if gh*ga>0: a=h
                else: e=h
            roots.append((a+e)/2)
        spread=max(roots)-min(roots)
        if spread>1e-3 and np.abs(g[idx[0]:idx[-1]+2]).max()>1e-4: found.append((db/r,len(idx),spread,np.abs(g[idx[0]:idx[-1]+2]).max(),roots))
print("samples",n,"multi-root cases",len(found),"time %.0fs"%(time.time()-T0))
for f in sorted(found)[:4]: print("d(m,b)/r=%.4f roots=%d spread=%.4f max|G| between=%.4f"%f[:4],np.round(f[4],4))
