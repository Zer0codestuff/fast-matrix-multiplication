#!/usr/bin/env python3
"""Compare the high pair with separately projected pinned public integer algorithms."""
from hybrid import *
def author(n,r):
    p=LIB/f'ZT/{n}x{n}x{n}_m{r}_ZT.json'
    j=json.loads(p.read_bytes())
    Y=[np.array(j[k],dtype=np.int64).reshape(r,n,n)for k in 'uvw']
    assert not j['z2'] and all(type(a) is int for k in 'uvw'for t in j[k]for a in t)
    Y[2]=Y[2].transpose(0,2,1)
    return Y,dict(file=str(p.relative_to(LIB)),sha=sh(p))
def pure(F):
    return [t for t in F if all(t)]
def physical(n,raw):
    return [tuple({i:int(c)for i,c in enumerate(w.ravel())if c}for w in t)for t in zip(*raw,strict=True)]
def ws(n,q,g):
    h=q+g;L=list(range(h));U=L[:];V=L[:]; data=load()
    src=next(u for u in data if u['file']=='derived/section2/2x2x2-r7-derived-e90d233.json')
    A=parse(src)
    shapes=((h,q,q),(h,h,q),(h,h,h),(q,h,h),(q,q,h),(q,q,q),(h,h,h))
    f=[coef(n,tuple(g[j]for g in A),[(q,h)]*3,s)for j,s in enumerate(shapes)]
    for j in range(g):U[j],U[q+j]=U[q+j],U[j]
    for j in range(min(g,q-g)):V[g+j],V[q+j]=V[q+j],V[g+j]
    T=f[6]
    P=[{(j,k):T[0][V[j],k]for j,k in product(L,repeat=2)},
       {(k,i):T[1][k,U[i]]for k,i in product(L,repeat=2)},
       {(j,i):T[2][V[j],U[i]]for j,i in product(L,repeat=2)}]
    return f[2],P
def main():
    R=[]
    for q,g,r in [(8,2,651),(10,2,1068),(8,4,1068),(10,4,1725),(12,2,1725),(12,4,2401),(8,8,2401)]:
        h=q+g;n=q+h
        raw,p=author(h,r); checksum=check(h,physical(h,raw))
        G,H0=ws(n,q,g)
        C1=[]
        for a,b,c in permutations(range(3)):
            # Reorient axes even when the shape is square.
            R0=[None]*3
            for t,(x,y) in enumerate(((0,1),(1,2),(0,2))):
                i,j=(a,b,c)[x],(a,b,c)[y]
                old=((min(i,j),max(i,j)))
                m=((0,1),(1,2),(0,2)).index(old)
                R0[t]=raw[m] if i<j else raw[m].transpose(0,2,1)
            C1.append(pure(ordinary(G,R0)))
        F0=min(C1,key=len)
        F1=pure(ordinary(H0,raw))
        name=f'q{q}'+(f'g{g}'if g!=2 else '')
        jf=HERE/f'rerouted-{name}-replay.json'
        if jf.exists():
            J=json.loads(jf.read_text())
            E=json.loads(gzip.decompress((HERE/J[1]['file']).read_bytes()))
            ht=E['construction']['base_parts']
            allF=[tuple(dict(u)for u in t)for t in E['factors']]
            f_pin=dict(file=J[1]['file'],sha=J[1]['sha'],replay=J[1]['mismatches'])
        else:
            _,allF,s=reroute(q,g,True)
            ht=s['base_parts']
            f_pin=dict(replay=check(n,allF))
        x=sum(ht[1:])
        physical_control=allF[:ht[0]]+F0+F1+allF[sum(ht):]
        checked=check(n,physical_control)
        alt=merge(physical_control)
        if len(alt)<len(physical_control):check(n,alt)
        ctrl_pin=None
        if x < len(F0)+len(F1) and len(alt)>len(allF):
            ctrl=HERE/f'public-unpaired-{name}-m{len(alt)}.json.gz'
            cand=HERE/f'public-paired-{name}-m{len(allF)}.json.gz'
            for ff,zz in ((ctrl,alt),(cand,allF)):
                o=dict(shape=[n]*3,physical=check(n,zz),factors=[[[[i,c]for i,c in sorted(u.items())]for u in t]for t in zz])
                ff.write_bytes(gzip.compress((json.dumps(o,separators=(',',':'))+'\n').encode(),mtime=0))
            ctrl_pin=dict(file=ctrl.name,sha=sh(ctrl))
            f_pin=dict(file=cand.name,sha=sh(cand))
        z=dict(n=n,q=q,g=g,known_pin=p,known_check=checksum,first=[len(f)for f in C1],second=len(F1),
            high_separate_projected=len(F0)+len(F1),high_joint_exact=x,complete_control_exact=checked,
            complete_control_after_two_factor_merges=len(alt),candidate=f_pin,control=ctrl_pin)
        print(z,flush=True);R.append(z)
    (HERE/'projected-public-comparator.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
