#!/usr/bin/env python3
"""All rank-one dyads in the ambient pairspans of binary 49s, and codim1 shrink."""
from global_pairspan_plane_rank3 import *
import subprocess,math,argparse
P=H.parent.parent/'rank48-public'

def one(T,m,ct,out):
    a,b=(m+1)%3,(m+2)%3
    A,B,C=[[t[y] for t in T] for y in (a,b,m)]
    mat=lambda x,y:sum(y<<(16*k) for k in bits(x))
    nat=[mat(x,y) for x,y in zip(A,B)]
    r=len(system_cols(nat));ct['pairrank',r]+=1
    basis={}
    for i,x in enumerate(nat):
        z=x
        while z:
            p=z.bit_length()-1
            if p not in basis:basis[p]=z;break
            z^=basis[p]
    D=[]
    for i,x in enumerate(nat):
        if len(system_cols(D+[x]))>len(D):D.append(x)
    assert len(D)==r
    dyad=lambda x:(sum((1<<i) for i in range(16) if x>>(16*i)&65535),next((x>>(16*i))&65535 for i in range(16) if x>>(16*i)&65535))
    F=[dyad(x) for x in D]
    inp=' '.join(str(t[j]) for j in (0,1) for t in F)+chr(10)
    Z=subprocess.run([str(H/'pair49_rank1.run'),'10000000',str(r)],input=inp,encoding='utf-8',capture_output=True,check=True)
    head,*rows=Z.stdout.splitlines();ss=rows.pop(0)
    assert ss.startswith('summary nodes ') and int(ss.split()[2])<10000000
    masks=[int(k) for k,s in map(str.split,rows) if int(s)==1];assert len(masks)==len(set(masks))
    assert {1<<i for i in range(r)}<=set(masks)
    G=[]
    for z in masks:
        w=xor_words(D[k] for k in bits(z));aa,bb=dyad(w)
        assert mat(aa,bb)==w
        G.append((z,aa,bb,w))
    E=[z for z,x,y,v in G if z.bit_count()>1];ct['extra_rank1',len(E)]+=1
    sl=[xor_words(v for v,c in zip(nat,C) if c>>j&1) for j in range(16)]
    def emit(H0,key):
        h=len(H0);V={};ct['candidate_bases']+=1
        for i,(z,x,y,w) in enumerate(H0):
            alpha=1<<i
            while w:
                p=w.bit_length()-1
                if p not in V:V[p]=(w,alpha);break
                u,v=V[p];w^=u;alpha^=v
            if not w:return
        U=[0]*h
        for j,w in enumerate(sl):
            z=0
            while w:
                p=w.bit_length()-1
                if p not in V:return
                u,v=V[p];w^=u;z^=v
            for i in bits(z):U[i]|=1<<j
        if not all(U):return
        nc=[]
        for (_,v,w,_),u in zip(H0,U):
            t=[0]*3;t[a]=v;t[b]=w;t[m]=u;nc.append(tuple(t))
        B0=tuple(sorted(nc));assert len(B0)==h
        R=residual(B0,shape,goal)
        compatible=member(system_cols(jacobian(B0,shape)),R)
        ct['binary',h]+=1;ct['mod4',h]+=compatible
        out.append({'mode':m,'hyperplane':key,'terms_mod2':B0,'compatible_mod4':compatible})
    if r<49:
        if math.comb(len(G),r)>100000:
            ct['basis_trial_bound',r]+=1;emit([t for t in G if t[0].bit_count()==1],None)
        else:
            for H0 in combinations(G,r):emit(H0,None)
        return
    assert nat==D
    comp=[]
    for e in E:
        U=e;B0=[]
        for x in comp:
            if x&e:U|=x
            else:B0.append(x)
        comp=B0+[U]
    for Z0 in comp:
        I=list(bits(Z0));K=[];P0={}
        for i in I:
            v=C[i];z=1<<i
            while v:
                j=v.bit_length()-1
                if j not in P0:P0[j]=(v,z);break
                w,u=P0[j];v^=w;z^=u
            if not v:K.append(z)
        ct['component_dim',len(I),len(K)]+=1
        if len(K)>20:ct['kernel_trial_bound',len(K)]+=1;continue
        for z in range(1,1<<len(K)):
            u=xor_words(K[j] for j in bits(z))
            q=u.bit_count()
            assert q>=2 and not xor_words(C[j] for j in bits(u))
            I0=[row for row in G if (row[0]&u).bit_count()%2==0]
            if len(I0)<48 or len(system_cols(z&u for z,a0,b0,v in I0))!=q-1:continue
            ct['feasible_hyperplanes']+=1
            if math.comb(len(I0),48)>100000:
                ct['basis_trial_bound',len(I0)]+=1
                p=[v for v in I0 if v[0].bit_count()==1];s=[];rank=0
                for v in I0:
                    if v[0].bit_count()==1:continue
                    new=len(system_cols([t[0]&u for t in s+[v]]))
                    if new==rank:continue
                    s.append(v);rank=new
                emit(p+s,u)
            else:
                for H0 in combinations(I0,48):emit(H0,u)

def main(args):
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();assert len(F)==4000
    S=[]
    for i in range(80):
        a,*L=F[50*i:50*(i+1)];assert a=='49'
        T=[tuple(map(int,l.split())) for l in L]
        assert len(T)==49 and xor_words(rank1(*x,shape) for x in T)==goal
        S.append(T)
    for i,T in enumerate(S[args.begin:args.end],args.begin):
        ct=Counter();out=[]
        for m in range(3):one(T,m,ct,out)
        rec={'index':i,'counts':[[k,v] for k,v in ct.items()],'candidates':out}
        (H/f'pair49_shrink_{i}.json').write_text(json.dumps(rec,separators=(',',':'))+chr(10))
        print(i,dict(ct),'new',len(out),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--begin',type=int,default=0);p.add_argument('--end',type=int,default=80)
    main(p.parse_args())
