"""Path-mass/rounded-DAG certificate, A257 existing add-only rank-313 program."""
from signed import *
def stage(d):
    n=d['source_inputs'];e=[([0]*n,[0]*n,0)]
    for i in range(n):
        v=[int(j==i)for j in range(n)];e.append((v,v[:],0))
    def take(a):
        s,p,t=e[abs(a)]
        return (s if a>=0 else [-x for x in s],p,t)
    for a,b in d['gates_signed_binary_adds']:
        assert 0<abs(a)<len(e) and 0<abs(b)<len(e)
        s,p,t=take(a);r,q,u=take(b)
        e.append(([x+y for x,y in zip(s,r)],[x+y for x,y in zip(p,q)],max(t,u)+1))
    o=[take(x) for x in d['outputs_signed_refs']]
    return [[x[i]for x in o]for i in range(3)]
def dag():
    f=P.parent/'astra-A'/'FMM-A257-native313-ternary-add-only-DAG.json';raw=f.read_bytes();s=json.loads(raw)['schemes'][1]
    M=[stage(a)for a in s['stages']]
    U,V,W=[a[0]for a in M];PU,PV,PW=[a[1]for a in M];lh=[max(a[2])for a in M]
    W=[list(t)for t in zip(*W)];PW=[list(t)for t in zip(*PW)]
    assert [len(U),len(V),len(W)]==[313]*3
    assert [x['additions']for x in s['stages']]==[401,457,615]
    orig=P.parent/'astra-A'/'FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json'
    can=json.loads(orig.read_bytes());T=[U,V,W];assert T==[can[k]for k in ('u','v','w')]
    return T,[PU,PV,PW],lh,hashlib.sha256(raw).hexdigest()
def calc():
    T,Z,lh,dig=dag();n=(7,7,9);eq=brent(T,n)
    out={}
    for mask in range(8):
        A,B,C=[Z[i]if mask>>i&1 else T[i]for i in range(3)]
        V=[]
        for g in range(63):
            X=[[],[]]
            for a,b,c,u,v in zip(A,B,C,*T[:2]):
                if not c[g]:continue
                q=Q(sum(map(abs,v)),sum(map(abs,u)));w=abs(c[g])
                X[0].append((a,q*w));X[1].append((b,w/q))
            traces=[]
            for side,(x,F) in enumerate(zip(X,(A,B))):
                H,Da,d=gram(x,len(F[0]))
                if mask>>side&1:
                    assert all(min(row)>=0 for row in H)
                    traces.append(Q(sum(Da),d))
                else:
                    y=make(H);check(H,y);traces.append(Q(sum(y['diag']),d))
            V.append(traces[0]*traces[1])
        q=max(V)
        out[str(mask)]={'beta_sq':Qlist(q),'argmax_output':V.index(q)}
    return {'path_depths':lh,'source_sha256':dig,'coefficients_verified':eq,'three_mask_weights':out,
            'exact_additions_by_stage':[401,457,615],
            'cancelling_paths_to_exact_zero':[sum(not x and bool(y)for a,b in zip(t,z)for x,y in zip(a,b))for t,z in zip(T,Z)]}
if __name__=='__main__':
    d=calc();f=P/'slp313.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==d
    else:f.write_text(json.dumps(d,indent=2)+'\n')
    print(d)
