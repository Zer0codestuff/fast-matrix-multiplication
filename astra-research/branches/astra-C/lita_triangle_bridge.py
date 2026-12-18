"""Exact rank-lowering triangle of two-term common-factor classes, if one exists."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import permutations, product, combinations
from pathlib import Path
import math,sys,json,os
from lita_exact_block_rank import read,write,chart,dense,normalize,add,block,BASE,OLD
from lita_pencil3 import lines

def null(cols):
    B,C=chart(cols);n=len(cols);W=[[F(c.get(j,0)) for c in C] for j in range(len(B))]; piv=[]
    for i in range(n):
        q=next((k for k in range(len(piv),len(W)) if W[k][i]),None)
        if q is None:continue
        k=len(piv);W[k],W[q]=W[q],W[k];piv.append(i);Q=W[k];J=Q[i];Q[:]=[v/J for v in Q]
        for j,r in enumerate(W):
            if j!=k and r[i]:W[j]=[x-r[i]*y for x,y in zip(r,Q)]
    out=[]
    for i in range(n):
        if i not in piv:
            v=[F(0)]*n;v[i]=F(1)
            for k,j in enumerate(piv):v[j]=-W[k][i]
            out.append(v)
    return out

def L(basis,vec):
    out={}
    for q,g in zip(basis,vec):
        if g:add(out,q,g)
    return out

def mk(A,B,C):
    a,qa=normalize(A);b,qb=normalize(B);c,qc=normalize(C)
    if qa and qb and qc:return (qa*qb*qc,a,b,c)

def mat1(a):
    for i,j in product(range(2),repeat=2):
        if a[i][j]:
            u=[a[k][j] for k in range(2)];v=[a[i][k]/a[i][j] for k in range(2)];
            assert all(a[k][l]==u[k]*v[l] for k,l in product(range(2),repeat=2));return u,v
    assert False,'rank zero unexpected'

def tensor(D):
    V={}
    for w,*T in D:
        for (i,u),(j,v),(k,q) in product(*(dense(t).items() for t in T)):
            h=(i,j,k);s=V.get(h,0)+w*u*v*q
            if s:V[h]=s
            else:V.pop(h,None)
    return V

def geom(S):
    A=dense(S[0][1]);B=[dense(t[2]) for t in S];C=[{i:k*t[0] for i,k in dense(t[3]).items()} for t in S];return A,B,C

def gauge(A,B,C,u,v):
    b=L(B,u);c=L(C,v)
    assert sum(a*q for a,q in zip(u,v))==1
    Z=[[F(int(i==j))-u[i]*v[j] for j in range(2)] for i in range(2)];m0,m1=mat1(Z)
    other=mk(A,L(B,m0),L(C,m1));assert other
    return b,c,other

def Vcheck(v,ug,uh,al,be):
    s=sum(x*y for x,y in zip(v[:2],ug));t=sum(x*y for x,y in zip(v[2:4],uh))
    K=al*s+be*t
    if K==0 or (s==0 and any(v[:2])) or (t==0 and any(v[2:4])):return None
    v=[x/K for x in v];return v[:2],v[2:4],s/K,t/K

def try_bridge(g,h,k,stats):
    ag,bg,cg=geom(g);ah,bh,ch=geom(h);ak,bk,ck=geom(k)
    As,Ac=chart([ag,ah,ak]);
    if len(As)!=2 or len(Ac[2])!=2:return
    be=Ac[2][1]/Ac[1][1]
    al=(Ac[2].get(0,F(0))-be*Ac[1].get(0,F(0)))/Ac[0][0]
    assert L([ag,ah],[al,be])==ak
    Nb=null(bg+bh)
    for U in Nb+[[a+t*b for a,b in zip(u,v)] for u,v in combinations(Nb,2) for t in (1,2,-1)]:
        ug=U[:2];uh=[-g for g in U[2:]];b=L(bg,ug)
        if not b or b!=L(bh,uh):continue
        stats['B_bridge']+=1
        kb,kv=chart(bk+[b]);found=None
        if len(kb)==len(chart(bk)[0]):
            stats['B_also_K']+=1
            w=[F(0),F(0)];j=next(i for i,v in enumerate(ug) if v);w[j]=1/(ug[j]*al)
            found=(w,[F(0),F(0)],1/al,F(0))
        else:
            Nc=null(cg+ch+ck)
            if not Nc:continue
            stats['C_combine_linear_dependence']+=1
            vals=Nc+[[u+t*v for u,v in zip(a,b)] for a,b in combinations(Nc,2) for t in (1,2,3,4)]
            for V in vals:
                found=Vcheck(V,ug,uh,al,be)
                if found:break
        if not found:continue
        vg,vh,s,t=found
        def norm(v,u,a):
            if a:return [x/a for x in v]
            w=[F(0),F(0)];j=next(i for i,q in enumerate(u) if q);w[j]=1/u[j];return w
        bg0,cg0,Og=gauge(ag,bg,cg,ug,norm(vg,ug,s))
        bh0,ch0,Oh=gauge(ah,bh,ch,uh,norm(vh,uh,t));assert bg0==bh0
        cc=L([cg0,ch0],[s,t]);K=mk(ak,b,cc)
        Rg=L([cg0,cc],[1,-al]);Rh=L([ch0,cc],[1,-be]);assert not L([Rg,Rh],[s,t])
        if s:
            Ao=L([ag,ah],[-t/s,1]);Co=Rh
        else:Ao=ag;Co=Rg
        Uo=mk(Ao,b,Co)
        H=[Og,Oh]+([Uo] if Uo else [])
        Kl=block([*k,K],0) if K else list(k)
        if len(H)+len(Kl)<4+len(k):
            assert tensor(g+h+k)==tensor(H+Kl), 'nonzero local replacement delta'
            stats['found']+=1
            return H+Kl

def run(f):
    dims,D=read(f);dead=set();new=[];ct=Counter();moves=[]
    suffix=int(os.environ.get("C_BRIDGE_SUFFIX","0"));low=max(0,len(D)-suffix) if suffix else 0
    tail=int(os.environ.get("C_BRIDGE_AVOID_TAIL","0"));high=len(D)-tail
    for ax in range(3):
        a=(ax+1)%3;b=(ax+2)%3;G=defaultdict(list)
        for j,z in enumerate(D[low:high],low):G[z[1+ax]].append(j)
        expand=os.environ.get('C_BRIDGE_EXPAND')=='1'
        rows=[v for v in G.values() if expand or len(v)==1 or (len(v)==2 and len({D[i][1+a] for i in v})==2 and len({D[i][1+b] for i in v})==2)]
        reps=[D[v[0]] for v in rows];ct['classes']+=len(rows);ct['double_classes']+=sum(len(v)==2 for v in rows)
        for c in lines(reps,ax,490018):
            ids=[j[0] for j in c]
            for tri in combinations(ids,3):
                done=False
                for g,h,k in permutations(tri):
                    if h<g or len(rows[g])<2 or len(rows[h])<2:continue
                    if not expand and (len(rows[g])!=2 or len(rows[h])!=2):continue
                    if any(j in dead for j in rows[k]):continue
                    for b0,c0 in [(a,b),(b,a)]:
                        for gp,hp in product(combinations(rows[g],2),combinations(rows[h],2)):
                            if dead.intersection((*gp,*hp)):continue
                            if any(D[v1][1+b0]==D[v2][1+b0] or D[v1][1+c0]==D[v2][1+c0] for v1,v2 in (gp,hp)):continue
                            src=[gp,hp,rows[k]];R=[[(D[j][0],D[j][ax+1],D[j][b0+1],D[j][c0+1]) for j in q] for q in src]
                            ct['class_triangles_tested']+=1
                            match=try_bridge(*R,ct)
                            if not match:continue
                            for w,v0,v1,v2 in match:
                                z=[None,None,None];z[ax],z[b0],z[c0]=v0,v1,v2;new.append((w,*z))
                            gone=[*gp,*hp,*rows[k]];dead.update(gone);moves.append([ax,b0,gone]);print('bridge',f.name,moves[-1],flush=True);done=True;break
                        if done:break
                    if done:break
    if moves:
        ans=[z for i,z in enumerate(D) if i not in dead]+new
        name='x'.join(map(str,dims))+f'_m{len(ans)}_triangle_bridge_Q.txt.gz'
        out=BASE/name
        if out.exists():
            ds,Z=read(out)
            if ds!=dims or Z!=ans:
                out=BASE/('suffix_'+str(suffix)+'_'+f.name.split('_')[1]+'_'+name)
                write(out,dims,ans)
        else:write(out,dims,ans)
        print('scheme',out.name,flush=True)
    print(f.name,dict(ct),flush=True)
    return dict(file=f.name,counts=dict(ct),moves=moves)

if __name__=='__main__':
    files=[Path(z) for z in sys.argv[1:]] or sorted((OLD/'schemes').glob('*_Q.txt.gz'),key=lambda f:int(f.name.split('_')[1][1:]))[:12]
    rows=[run(f) for f in files]
    with (BASE/('C-FMM-17-triangle-bridge-mixed-'+str(len(files))+'-suffix'+os.environ.get('C_BRIDGE_SUFFIX','0')+'-expand'+os.environ.get('C_BRIDGE_EXPAND','0')+'-avoid'+os.environ.get('C_BRIDGE_AVOID_TAIL','0')+'.json')).open('x') as out:json.dump(rows,out,indent=2);out.write('\n')
