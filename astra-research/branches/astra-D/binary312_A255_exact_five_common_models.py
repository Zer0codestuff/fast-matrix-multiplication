"""Enumerate exact binary fixed-W five-common contacts, before letting W move."""
from binary312_A255_all_affine_template_quadratic import *
from pathlib import Path
import tempfile
def run(opt):
    U,H,_=axes();M=[U[q]for q in 'uv'];T=load_all()[0];assert exact(T)==target
    Q=json.loads(Path('binary312_A255_all_affine_W_exception_groups.json').read_bytes())
    X=json.loads(Path('binary312_A255_all_affine_template_filter_result.json').read_bytes())['linear_contact']
    ids=sorted({x['group']for x in X})
    d,pairs,B,_=qb(T,H);CL=[];XR=[([i+1 for i in bits(w)],0)for w in B.values()]
    n=d
    for i,(a,b)in enumerate(pairs,56):CL.extend([[-i,a+1],[-i,b+1],[i,-a-1,-b-1]])
    aliases={}
    def alias(S):
        nonlocal n
        assert S
        if S.bit_count()==1:return S.bit_length()
        if S not in aliases:
            n+=1;aliases[S]=n;XR.append(([i+1 for i in bits(S)]+[n],0))
        return aliases[S]
    def raw(h,J):
        D=len(M[h][0]);C=[0]*D;R=[0]*D
        for j in J:
            for i,v in enumerate(H[h][j]):C[i]^=v;R[i]^=M[h][j][i]&1
        return zip(C,R)
    sels={}
    for i in ids:
        h=Q[i]['axis'];J=Q[i]['slots']
        n+=1;s=n;sels[s]=i
        for j in J[1:]:
            for w,r in raw(h,[J[0],j]):
                if w:
                    v=alias(w);CL.append([-s,v if r else -v])
                elif r:CL.append([-s])
        C=[]
        for w,r in raw(h,[J[0]]):
            if w:
                v=alias(w);C.append(-v if r else v)
            elif r:C=None;break
        if C is not None:CL.append([-s]+C)
    CL.append(list(sels))
    Xfmt=['x'+str(L[0] if r else -L[0])+' '+' '.join(str(x)for x in L[1:])+' 0\n'for L,r in XR]
    crm='../astra-F/sat-local/cms/build/cryptominisat5'
    tmp=opt.output.with_suffix('.xcnf');log=opt.output.with_suffix('.solver.log');V=[]
    for k in range(opt.models):
        with tmp.open('w')as f:
            print('p cnf',n,len(CL)+len(XR),file=f)
            for c in CL:print(*c,0,file=f)
            f.writelines(Xfmt)
        with log.open('w')as w:
            try:res=subprocess.run([crm,'--maxtime',str(opt.limit),'--verb','0',str(tmp)],stdout=w,stderr=w,timeout=opt.limit+8)
            except subprocess.TimeoutExpired:print('timeout',flush=True);break
        if res.returncode!=10:
            print('stop',res.returncode,flush=True);break
        A={int(x)for l in log.read_text().splitlines()if l.startswith('v ')for x in l.split()[1:]if int(x)>0}
        z=sum(1<<(i-1)for i in A if i<=55);F=model(z,T,H);assert exact(F)==target
        sg=[i for s,i in sels.items()if s in A]
        assert sg
        for i in sg:
            h=Q[i]['axis'];S=Q[i]['slots'];assert len({F[j][h]for j in S})==1 and F[S[0]][h]
        G=reduce(F);assert exact(G)==target
        V.append(dict(point=hex(z),groups=[Q[i]for i in sg],group_ids=sg,products=len(G),raw_scheme=F))
        print(k,'point',hex(z),'groups',sg,'after merges',len(G),flush=True)
        opt.output.write_text(json.dumps(dict(tested_groups=len(ids),vars=n,xors=len(XR),models=V),indent=2))
        if len(G)<313:break
        if opt.distinct_groups:
            for s,i in sels.items():
                if i in sg:CL.append([-s])
        else:CL.append([-i if i in A else i for i in range(1,56)])
    if not V:opt.output.write_text(json.dumps(dict(tested_groups=len(ids),vars=n,xors=len(XR),models=V),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--models',type=int,default=16);P.add_argument('--limit',type=int,default=40);P.add_argument('--distinct-groups',action='store_true');run(P.parse_args())
