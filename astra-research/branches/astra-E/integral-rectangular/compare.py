#!/usr/bin/env python3
from core import *
import math,sys

def prior(cap,data,known=()):
    C={(a,b,c):a*b*c for a in range(1,cap+1)for b in range(a,cap+1)for c in range(b,cap+1)}
    K={i:['classical',i]for i in C}
    def upd(s,r,recipe):
        a=tuple(sorted(s))
        if a in C and r<C[a]:
            C[a]=r;K[a]=recipe;return 1
        return 0
    for d in data:
        if max(d['format'])<=cap:upd(d['format'],d['rank'],['catalogue-Z',d['file']])
    for s,r,t in known:upd(s,r,['prior owner replay',t])
    order=sorted(C,key=lambda s:math.prod(s))
    for loops in itertools.count():
        n=0
        for a in order:
            l=list(a)
            for i,k in enumerate(a):
                if k<cap:
                    b=list(a);b[i]+=1;b=tuple(sorted(b))
                    n+=upd(a,C[b],['crop',b,K[b]])
                for j in range(1,k//2+1):
                    p=l.copy();q=l.copy();p[i]=j;q[i]=k-j
                    p,q=tuple(sorted(p)),tuple(sorted(q))
                    n+=upd(a,C[p]+C[q],['sum',i,p,q,K[p],K[q]])
            for u in itertools.product(*[tuple(i for i in range(1,k+1)if k%i==0)for k in a]):
                if u in ((1,1,1),a):continue
                v=tuple(sorted(k//i for k,i in zip(a,u)));p=tuple(sorted(u))
                n+=upd(a,C[p]*C[v],['product',u,v,K[p],K[v]])
        if n==0:break
    return C,K

def leaves(data,maximum=5,alts=3):
    K=defaultdict(list)
    for r in data:
        if max(r['format'])>maximum:continue
        K[tuple(sorted(r['format']))].append(r)
    T={}
    for s,L in K.items():
        L=sorted(L,key=lambda x:(x['rank'],0 if (x.get('file')or '').startswith('known/')else 1,x.get('additions',10**9)))
        W=[]
        for x in L:
            try:V=parse(x)
            except (AssertionError,ValueError,IndexError):continue
            if V is not None:W.append((x['file'],V,tuple(x['format'])))
            if len(W)>=alts:break
        T[s]=W
    return T
def bset(M):return int.from_bytes(np.packbits(M,bitorder='little').tobytes(),'little')
def drop_sets(s,l):
    return [tuple(itertools.combinations(range(x),i))for i,x in zip(l,s)]
def make_plane(A,rules):
    M,N,P=rules
    return [A[0][:,M,:][:,:,N],A[1][:,N,:][:,:,P],A[2][:,M,:][:,:,P]]
def small_crops(A,s,bs,scope=2):
    D0=[[()] + [(i,)for i in range(x)]for x in s]
    if scope==2:
        for i,k in enumerate(s):
            if k<=16:D0[i]+=list(itertools.combinations(range(k),2))
    E=[[[j for j in range(x)if j not in g]for g in L]for x,L in zip(s,D0)]
    menu=[]
    for a,(i,j)in enumerate(((0,1),(1,2),(0,2))):
        R=A[a];mm={}
        for u,B in enumerate(E[i]):
            rb=R[:,B,:]
            for v,C in enumerate(E[j]):
                if len(D0[i][u])+len(D0[j][v])>scope:continue
                mm[u,v]=bset(~rb[:,:,C].any(axis=(1,2)))
        menu.append(mm)
    out={}
    for i,j,k in itertools.product(*[range(len(g))for g in D0]):
        g=[D0[0][i],D0[1][j],D0[2][k]]
        if sum(map(len,g))>scope:continue
        b=tuple(s[a]-len(q)for a,q in enumerate(g))
        z=len(A[0])-(menu[0][i,j]|menu[1][j,k]|menu[2][i,k]).bit_count()
        if z<out.get(b,(10**9,None))[0]:out[b]=z,g
    return out

def main():
    maximum=int(sys.argv[1])if len(sys.argv)>1 else 4
    cap=4*maximum;data=load();C,K=prior(cap,data,[((8,8,8),336,'D1047'),((8,12,12),720,'D1071')])
    L=leaves(data,maximum,2);done=[];champ={}
    hits=[]
    for s in itertools.combinations_with_replacement(range(1,maximum+1),3):
        if s.count(1)>1:continue
        W=L.get(s,[]) if min(s)>1 else [('classical',classic(s),s)]
        for label,I,shape in W:
            for t in sorted(set(itertools.permutations(s))):
                if t[0]<2 or t[2]<2:continue
                d=tuple(4*x for x in t);base=C[tuple(sorted(d))]
                # Include dominated rows through +6% (and all prior ties).
                if len(I[0])*48>1.06*base+4:continue
                V=orient(I,shape,t)
                for typ in [(0,0,0),(0,1,0),(2,0,2),(1,0,1)]:
                    A=expanded(t,V,typ)
                    J=small_crops(A,d,C)
                    updates={}
                    for y,(r,g) in J.items():
                        k=tuple(sorted(y))
                        if k not in C:continue
                        if r<champ.get(k,(10**9,None))[0]:
                            Wn=dict(inner=t,source=label,styles=typ,deleted=g,orientation=y,threshold=C[k],product_count=r)
                            champ[k]=r,Wn
                            if r<C[k]:
                                print('strict',k,Wn,flush=True)
                                hits.append(Wn)
                    done.append([t,label,typ,len(A[0]),base,len(J)])
        print('done',s,len(done),flush=True)
    rep=dict(catalogue_sha256=sh(CAT),outer_sha256=SH,prior_pass='integer catalogue + all crops, splits, tensor products (ordinary fixed point); D1047/D1071 as prior',
             cap=cap,crop_scope='at most two coordinate deletions total; exact dead terms count',
             all_rows=done,champions=[[s,r,K[s],z]for s,(r,z)in sorted(champ.items())],strict_hits=hits)
    f=HERE/f'coordinate-cap{cap}.json';f.write_text(json.dumps(rep,separators=(',',':'))+'\n')
    print(f,sh(f),'runs',len(done),'hits',len(hits),flush=True)
if __name__=='__main__':main()
