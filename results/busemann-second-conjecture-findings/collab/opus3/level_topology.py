"""Topology of {F + 2eS = 0} in a block (box in the Hessian eigenbasis) around the certified zero of kicked_slice.py (scaled limit, P=(1,0), lam=25),
for S on both sides of S*.  Marching tetrahedra on a grid: components, Euler characteristic, boundary circles."""
import numpy as np, itertools
lam=25.; mu=np.array([-.19,-.17]); q={(1,1):(.6,.8),(1,2):(.6,-.8),(-1,1):(.6,-.8),(-1,2):(.6,.8)}
def end(s,n1,n2,e):
    y=[mu[0]+0*n1,mu[1]+0*n1]; v=[s*n1,s*n2]; x=0
    for k in (1,2):
        y=[y[i]+v[i]*(k-x) for i in (0,1)]; x=k; a=q[s,k]; t=a[0]*y[0]+a[1]*y[1]; d=lam*t/np.sqrt(1+t*t); v=[v[i]+d*a[i] for i in (0,1)]
    return y[0]+v[0]*(e-x)
F=lambda n1,n2,e:end(-1,n1,n2,e)-end(1,n1,n2,e)
z=np.array([.37914421,.09768,2.3192]); 
from scipy.optimize import fsolve
def G(u,h=1e-5):
    g=[(F(*(u+d))-F(*(u-d)))/(2*h) for d in np.eye(3)*h]; return [g[0],g[1],F(*u)-u[2]*g[2]]
def G2(u,h=1e-5): return [(F(*(u+d))-F(*(u-d)))/(2*h) for d in np.eye(3)*h]
z=fsolve(G,z,xtol=1e-12); h=1e-5; S=-(F(z[0],z[1],z[2]+h)-F(z[0],z[1],z[2]-h))/(4*h); print('zero',z.round(6),'S*',round(S,6))
H=np.array([(np.array(G2(z+d))-np.array(G2(z-d)))/2e-4 for d in np.eye(3)*1e-4]); ev,V=np.linalg.eigh((H+H.T)/2); print('Hessian eigenvalues',ev.round(3)); M=V*np.sqrt(2/abs(ev))   # signature (-,-,+)
def topo(S,rad,n):
    g=np.linspace(-1,1,n); X=np.array(np.meshgrid(g,g,2*g,indexing='ij')); W=rad*np.tensordot(M,X,1)+z[:,None,None,None]; f=F(*W)+2*S*W[2]
    f=f.ravel(); ins=np.ones(n**3,bool); idx=np.arange(n**3).reshape(n,n,n); cells=idx[:-1,:-1,:-1].ravel(); st=[n*n,n,1]; polys=[]
    for p in itertools.permutations(range(3)):
        v=[cells]; 
        for a in p: v.append(v[-1]+st[a])
        v=np.stack(v,1); pos=f[v]>0; c=pos.sum(1); keep=ins[v].all(1)&(c>0)&(c<4); polys+= [(t,pp) for t,pp in zip(v[keep],pos[keep])]
    edges={}; E={}; F2=0
    for t,pp in polys:
        A,B=t[pp],t[~pp]; key=lambda a,b:edges.setdefault((min(a,b),max(a,b)),len(edges))
        cyc=[key(a,b) for a in A for b in B] if 1 in (len(A),len(B)) else [key(A[0],B[0]),key(A[0],B[1]),key(A[1],B[1]),key(A[1],B[0])]
        F2+=1
        for a,b in zip(cyc,cyc[1:]+cyc[:1]): E[(min(a,b),max(a,b))]=E.get((min(a,b),max(a,b)),0)+1
    par=list(range(len(edges)))
    def find(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for a,b in E: par[find(a)]=find(b)
    bd=[k for k,c in E.items() if c==1]; adj={}
    for a,b in bd: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    seen=set(); nb=0
    for a in adj:
        if a not in seen:
            nb+=1; st_=[a]
            while st_:
                u=st_.pop()
                if u not in seen: seen.add(u); st_+=adj[u]
    return dict(components=len({find(a) for a in range(len(edges))}),euler=len(edges)-len(E)+F2,boundary_circles=nb,max_edge_degree=max(E.values()))
for rad in (.05,.02):
    ds=.25*rad**2/(2*z[2])
    for n in (24,40): print('block',rad,'grid',n,' S*-ds:',topo(S-ds,rad,n),' S*+ds:',topo(S+ds,rad,n))
