"""Complete unbounded-length affine matrix-rank DP on each outside quotient packet."""
from fmm_a182_dominant_fiber_search import *

def assignment(C,q):
    B={}
    for i,x in enumerate(C):
        y=1<<i
        while x:
            h=x.bit_length()-1
            if h not in B:B[h]=(x,y);break
            u,v=B[h];x^=u;y^=v
    s=0
    while q:
        h=q.bit_length()-1
        if h not in B:return None
        u,v=B[h];q^=u;s^=v
    return s

def solve(S,X,Y,u,v,cap):
    C=Coord(q for q,m,w in S);d=len(C.B);L=[C.to(q) for q,m,w in S];target=C.to(X);P=assignment(L,target);assert P is not None
    r,K=kernel(L);assert r==d;F={0:(0,0)};count=[]
    for J,G in K:
        Q=0
        for i in J:
            if P>>i&1:Q^=L[i]
        e=rowrank(L[i]|(S[i][1]<<d) for i in J)
        q0=dict(atoms=len(J),quotient_rank=len(J)-len(G),joint_rank=e);count.append(q0)
        if e>cap:return None,count
        H={0:(0,0)}
        for i in J:
            z=L[i]|(S[i][1]<<d);J0=dict(H)
            for k,(w,t) in H.items():
                x=k^z;p0=J0.get(x)
                if p0 is None or w+1<p0[0]:J0[x]=(w+1,t|(1<<i))
            H=J0
        assert len(H)==1<<e
        S0=[(z>>d,w,t) for z,(w,t) in H.items() if z&((1<<d)-1)==Q]
        assert len(S0)==1<<(e-q0['quotient_rank']);q0['target_fiber']=len(S0)
        D={}
        for z,(w,t) in F.items():
            for x0,a,b in S0:
                x=z^x0;p0=D.get(x)
                if p0 is None or w+a<p0[0]:D[x]=(w+a,t|b)
        F=D
    vals=Counter();marginal=Counter();best=1000;win=[]
    for m,(w,t) in F.items():
        r=rankmat(m^Y,u,v);vals[w,r]+=1;marginal[r]+=1
        if w+r<best:best=w+r;win=[]
        if w+r==best and len(win)<30:win.append((w,r,t,m^Y))
    return (best,win,vals,marginal,len(F)),count

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('matroid',type=Path);p.add_argument('saturation',type=Path);p.add_argument('out',type=Path);p.add_argument('--state-exponent-cap',type=int,default=19);a=p.parse_args()
    Z=json.loads(a.matroid.read_bytes());T=Z['column_directions'];S=json.loads(a.saturation.read_bytes());H=max(S['results'],key=lambda p:p['anchor']);I=H['packet_directions'];assert H['complete'];
    orig=[tuple(bits0(v) for v in T[i]) for i in I];base=set(orig);fresh=set(tuple(int(v,16) for v in t) for t in H['fresh_bit_factors']);all0=base|fresh
    sh,W=srcdata(a.native);full=[tuple(bits0(v) for v in w) for w in W];A=[i for i,w in enumerate(full) if w in base];assert len(A)==H['anchor']
    F0=Counter((k,v) for w in all0 for k,v in enumerate(w));(axis,x0),its=max(F0.items(),key=lambda z:z[1]);order=[axis,*[k for k in range(3) if k!=axis]];Q=[Coord(v[k] for v in orig) for k in order];D=[len(q.B) for q in Q];u0=Q[0].to(x0);u0i=list(indices(u0));b1,b2=D[1]*D[2],D[2];shift=u0i[0]*b1;mask=(1<<b1)-1
    S=[]
    def rep(v):
        u,v,w=[q.to(v[k]) for q,k in zip(Q,order)]
        t=bar(bar(w,list(indices(v)),b2),list(indices(u)),b1)
        z=(t>>shift)&mask;return t^bar(z,u0i,b1),z
    X,Y=0,0
    for i in A:
        q,m=rep(full[i]);X^=q;Y^=m
    for w in sorted(all0):
        if w[axis]==x0:continue
        q,m=rep(w);assert q;S.append((q,m,w))
    P={}
    for q,m,w in S:
        u=list(w)
        if (Q[0].to(w[axis])>>u0i[0])&1:u[axis]^=x0
        z=tuple(u);assert rep(z)==(q,0)
        P[q]=z
    baseQ=list(P.values());liftQ,d,r,H,total=segre(baseQ,40000)
    assert liftQ is not None and r==rowrank(q for q,m,w in S)
    def lift(U):
        M=[]
        for z in U:
            q,m=rep(z);assert q and m==0
            M.append((q,0,z));w=list(z);w[axis]^=x0;w=tuple(w);q0,m=rep(w);assert q==q0 and m;M.append((q,m,w))
        return sorted(M,key=lambda w:w[2])
    allS=[('old exact rank-one packet span',S),('old quotient directions with both lifts',lift(baseQ)),('all rank-one points in entire quotient span with both lifts',lift(baseQ+liftQ))];Z0=[]
    def verify(win,U):
        w,r,Z,M=win;W0=[U[i][2] for i in indices(Z)];assert len(W0)==w
        for v,z in matrix_split(M,D[1],D[2]):
            t=[0,0,0];t[axis]=x0;t[order[1]]=Q[1].from0(v);t[order[2]]=Q[2].from0(z);W0.append(tuple(t))
        T0=set()
        for i in A:T0.symmetric_difference_update(j for j,c in sp((W[i],1),sh) if c.denominator==1 and int(c)%2)
        for v in W0:
            x,y,z=map(list,map(indices,v));u,v0,w0=[sh[j]*sh[(j+1)%3] for j in range(3)]
            T0.symmetric_difference_update((i*v0+j)*w0+k for i,j,k in product(x,y,z))
        assert not T0 and len(W0)==w+r
        return dict(outside_atoms=[list(map(hex,U[i][2])) for i in indices(Z)],matrix_rank=r,all_atoms=[list(map(hex,t)) for t in W0])
    for label,U in allS:
        out,R=solve(U,X,Y,D[1],D[2],a.state_exponent_cap);ans=dict(label=label,atoms=len(U),packets=R,complete=out is not None)
        if out is not None:
            b,V,E,J,n=out;ans.update(best=b,num_affine_matrices=n,counts=[(h,i,w) for (h,i),w in sorted(E.items())],matrix_rank_marginal=J,
               witnesses=[verify(t,U) for t in V]);
        Z0.append(ans);print({k:v if not isinstance(v,list) else len(v) for k,v in ans.items()},[(z['atoms'],z['joint_rank']) for z in R],flush=True)
    with a.out.open('x') as q:json.dump(dict(source=str(a.saturation),native_anchors=A,fiber_axis=axis,fiber=hex(x0),quotient_rank=r,
       quotient_factor_dims=d,quotient_old_rankone_points=len(baseQ),quotient_complete_all_rankone_points=total,results=Z0,
       scope='Exact optimal binary rank with arbitrary dominant-fiber remainder, and outsiders constrained by the indicated quotient or full packet span. Does not cover arbitrary products with quotients outside that span.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
