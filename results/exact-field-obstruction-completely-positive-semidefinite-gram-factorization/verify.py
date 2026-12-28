#!/usr/bin/env python3
"""Exact standard-library controls. No numerical approximations or solver."""
from fractions import Fraction as F
from itertools import product
from math import isqrt,prod
from hashlib import sha256
import json
from collections import Counter

checks=Counter()
def ck(ok,key):
    assert ok,key
    checks[key]+=1

def graph(ps):
    vertices=['o']; edges={}; faces=[]; bases=[]; cylinders=[]
    def edge(a,b,q):
        e=tuple(sorted((a,b))); assert a!=b
        if e in edges: assert edges[e]==q
        edges[e]=q; return e
    def face(a,b,c):
        fs=tuple(sorted((a,b,c))); assert len(set(fs))==3 and fs not in faces
        p=prod(edges[tuple(sorted(e))] for e in ((a,b),(b,c),(a,c)))
        ck(isqrt(p)**2==p,'literal_face_squareclass')
        faces.append(fs)
    for i,p in enumerate(ps):
        a,b=f'a{i}',f'b{i}'; us=[f'u{i}_{j}' for j in range(6)]; apex=f'f{i}'
        vertices += [a,b]+us+[apex]; vs=['o',a,b]*2; bases.append(('o',a,b,p))
        edge('o',a,p);edge(a,b,1);edge(b,'o',1)
        q=[]
        for j in range(6):
            nxt=(j+1)%6; qj=edges[tuple(sorted((vs[j],vs[nxt])))];q.append(qj)
            edge(us[j],us[nxt],qj);edge(us[j],vs[j],1);edge(us[j],vs[nxt],qj)
        for j in range(6):
            n=(j+1)%6;face(us[j],us[n],vs[n]);face(us[j],vs[j],vs[n])
        bit=0
        for j in range(6):
            edge(apex,us[j],p if bit else 1);bit ^= q[j]==p
        ck(not bit,'cap_closure')
        for j in range(6):face(apex,us[j],us[(j+1)%6])
        ck(prod(q)==p*p,'actual_doubled_walk');cylinders.append((vs,us,apex))
    ck(len(vertices)==1+9*len(ps) and len(edges)==27*len(ps) and len(faces)==18*len(ps),'exact_graph_counts')
    return vertices,edges,faces,bases,cylinders

def labels(g):
    vertices,edges,faces,bases,_=g
    # Coordinate dictionary on trace-orthogonal P_v/X_e bank.
    a=lambda v:('v',v); x=lambda e:('e',e)
    out=[]
    for v in vertices:out.append(('vertex', {a(v):F(1)}, (v,)))
    for e,q in sorted(edges.items()):
        u,v=e
        for t in (F(1),F(-1),F(2)):
            for s in (t,-1/(q*t)):
                out.append(('edge',{a(u):F(1),a(v):q*s*s,x(e):s},(u,v,q,s)))
    for u,v,w in faces:
        uv,uw,vw=(u,v),(u,w),(v,w);q,r,s=edges[uv],edges[uw],edges[vw];d=F(isqrt(q*r*s),s)
        ck(d*d*s==q*r,'triangle_rational_coefficient')
        out.append(('triangle',{a(u):F(1),a(v):F(q),a(w):F(r),x(uv):F(1),x(uw):F(1),x(vw):d},(u,v,w,q,r,s)))
    for o,a0,b,p in bases:
        c=F(1,isqrt(p)+(isqrt(p)**2!=p))
        out.append(('guard',{a(o):F(3,2),a(a0):F(3,2),a(b):F(3,2),x(tuple(sorted((o,a0)))):c,x(tuple(sorted((a0,b)))):F(1),x(tuple(sorted((o,b)))):F(1)},(o,a0,b,p,c)))
    return out

# Actual scalar entries are rational multiples of sqrt(q); products at the
# same matrix cell have the same q. For triangle outer products, sqrt(qr)
# is exactly d sqrt(s). Check this without floating point.
def physical(coeff,edges):
    m={}
    for (typ,key),c in coeff.items():
        if typ=='v':m[(key,key)]=(c,1)
        else:
            u,v=key;q=edges[key];m[(u,v)]=(c,q);m[(v,u)]=(c,q)
    return m

def outer(vec,edges):
    m={}
    for u,(c,q) in vec.items():
        for v,(d,r) in vec.items():
            s=1 if u==v else edges[tuple(sorted((u,v)))]; z=isqrt(q*r*s)
            assert z*z==q*r*s
            m[(u,v)]=(c*d*F(z,s),s)
    return m

def scalar(ps):
    g=graph(ps);vertices,edges,faces,bases,_=g; ls=labels(g); mats=[]
    for typ,coeff,args in ls:
        m=physical(coeff,edges);mats.append(m)
        if typ=='vertex':
            v,=args;ck(m==outer({v:(F(1),1)},edges),'physical_rank_one')
        elif typ=='edge':
            u,v,q,t=args;ck(m==outer({u:(F(1),1),v:(t,q)},edges),'physical_rank_one')
        elif typ=='triangle':
            u,v,w,q,r,s=args;ck(m==outer({u:(F(1),1),v:(F(1),q),w:(F(1),r)},edges),'physical_rank_one')
        else:
            _,_,_,p,c=args;a2=c*c*p
            ck(F(1,4)<=a2<=1,'guard_exact_weight_interval')
            ck(F(3,2)>1 and F(3,2)*(F(3,2)+F(1,2))>2 and F(1,2)-2*F(1,2)<0,'guard_exact_uniform_sign')
    n=len(ls);ck(n==1+190*len(ps),'exact_factor_count')
    L=4*prod(p*(isqrt(p)+(isqrt(p)**2!=p)) for p in ps)
    dig=sha256(); nnz=0
    for i,(ti,ci,ai) in enumerate(ls):
        row=[]
        for j,(tj,cj,aj) in enumerate(ls):
            val=F(0)
            for cell,(a,q) in mats[i].items():
                b,r=mats[j].get(cell,(0,q));assert q==r;val+=a*b*q
            bank=sum(a*cj.get(key,0)*(1 if key[0]=='v' else 2*edges[key[1]]) for key,a in ci.items())
            ck(val==bank and val>=0 and (L*L*val).denominator==1,'actual_full_integer_gram')
            nnz+=val>0;row.append(str(int(L*L*val)))
        dig.update((','.join(row)+'\n').encode())
    for j in range(len(vertices),len(vertices)+6*len(edges),2):
        val=sum(a*mats[j+1].get(cell,(0,q))[0]*q for cell,(a,q) in mats[j].items())
        ck(val==0,'actual_edge_orthogonality')
    return {'primes':ps,'vertices':len(vertices),'edges':len(edges),'faces':len(faces),'order':n,'gram_nonzeros':nnz,'scale':L,'integer_gram_sha256':dig.hexdigest()}

# Sparse exact rational matrices. Block dimension four gives unit Gram norms
# by scaling the vertex matrices by 1/2. A nontrivial rational symmetric S
# satisfying S^2=pI can realize every edge/triangle constraint before guards.
def add(*ms):
    out={}
    for m in ms:
        for k,v in m.items():out[k]=out.get(k,F(0))+v
    return {k:v for k,v in out.items() if v}
def scale(c,m):return {k:c*v for k,v in m.items() if c*v}
def tr(m):return {(j,i):x for (i,j),x in m.items()}
def mul(a,b):
    by={}
    for (i,j),x in b.items():by.setdefault(i,[]).append((j,x))
    out={}
    for (i,j),x in a.items():
        for k,y in by.get(j,[]):out[i,k]=out.get((i,k),F(0))+x*y
    return {k:v for k,v in out.items() if v}
def dot(a,b):return sum(x*b.get(k,0) for k,x in a.items())
def diag(d):return {(i,i):F(1) for i in range(d)}
def block2(a,b):return {(i,j):F(x) for h in range(2) for i,j,x in [(2*h,2*h,a),(2*h,2*h+1,b),(2*h+1,2*h,b),(2*h+1,2*h+1,-a)] if x}
def rot(v):
    a=F(3,5);b=F(4,5)*(-1 if v%2 else 1)
    return {(i,j):x for h in range(2) for i,j,x in [(2*h,2*h,a),(2*h,2*h+1,-b),(2*h+1,2*h,b),(2*h+1,2*h+1,a)]}
def put(m,u,v):return {(4*u+i,4*v+j):x for (i,j),x in m.items()}
def psd(m):
    ids=sorted({i for ij in m for i in ij});a=[[m.get((i,j),F(0)) for j in ids] for i in ids]
    while a:
        if any(a[i][i]<0 for i in range(len(a))):return False
        piv=next((i for i in range(len(a)) if a[i][i]>0),None)
        if piv is None:return not any(x for row in a for x in row)
        a=[[a[i][j]-a[i][piv]*a[piv][j]/a[piv][piv] for j in range(len(a)) if j!=piv] for i in range(len(a)) if i!=piv]
    return True

def rational_blocks(ps,squares=False):
    g=graph(ps);vs,es,fs,bs,cyl=g;ls=labels(g);idx={v:i for i,v in enumerate(vs)};I=diag(4);rots={v:rot(i) for v,i in idx.items()};P={v:scale(F(1,2),put(I,idx[v],idx[v])) for v in vs}
    reps={}
    for p in ps:
        if squares:S=scale(isqrt(p),I)
        else:
            a,b=next((a,b) for a,b in product(range(isqrt(p)+1),repeat=2) if a*a+b*b==p)
            S=block2(a,b)
        ck(mul(S,S)==scale(p,I) and S==tr(S),'actual_rational_root_operator');reps[p]=S
    xs={};trans={}
    for (u,v),q in es.items():
        W=mul(mul(rots[u],I if q==1 else reps[q]),tr(rots[v]));trans[u,v]=W;trans[v,u]=tr(W)
        X=scale(F(1,2),add(put(W,idx[u],idx[v]),put(tr(W),idx[v],idx[u])));xs[u,v]=X
        ck(mul(X,X)==scale(q,add(mul(P[u],P[u]),mul(P[v],P[v]))) and mul(X,P[u])==mul(P[v],X) and mul(X,P[v])==mul(P[u],X),'actual_edge_operator_identities')
    for u,v,w in fs:
        q,r,s=es[u,v],es[u,w],es[v,w];d=F(isqrt(q*r*s),s)
        ck(mul(trans[v,u],trans[u,w])==scale(d,trans[v,w]),'actual_non_diagonal_face_transport')
    for o,a,b,p in bs:
        L=mul(mul(trans[o,b],trans[b,a]),trans[a,o]);ck(mul(L,L)==scale(p,I),'actual_base_square_holonomy')
        ck(L==mul(mul(rots[o],reps[p]),tr(rots[o])),'actual_base_root_holonomy')
    mats=[];fails=0
    for typ,co,args in ls:
        actual=add(*(scale(c,P[key] if ty=='v' else xs[key]) for (ty,key),c in co.items()));mats.append(actual)
        if typ=='guard':
            good=psd(actual);ck(good==squares,'actual_guard_positive_or_negative');fails+=not good
        else:ck(psd(actual),'actual_rational_pre_guard_psd')
    for i,(_,ci,_) in enumerate(ls):
        for j,(_,cj,_) in enumerate(ls):
            bank=sum(a*cj.get(key,0)*(1 if key[0]=='v' else 2*es[key[1]]) for key,a in ci.items())
            ck(dot(mats[i],mats[j])==bank,'actual_block_full_same_gram')
    for j in range(len(vs),len(vs)+6*len(es),2):ck(not mul(mats[j],mats[j+1]),'actual_block_orthogonal_products')
    return {'labels':ps,'perfect_square_control':squares,'ambient':4*len(vs),'non_psd_guards':fails,'all_other_factors_psd':True,'exact_same_gram':True}

result={'scalar':[scalar(ps) for ps in ([2],[2,3],[2,3,5],[2,3,5,7])], 'block':[rational_blocks(ps) for ps in ([2],[2,5],[2,5,13])]+[rational_blocks([4],True)]}
result['checks']=dict(sorted(checks.items()));result['total_checks']=sum(checks.values());print(json.dumps(result,sort_keys=True,indent=2))
