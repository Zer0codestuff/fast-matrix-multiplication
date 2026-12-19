"""Palette-level feasibility of any five common factors in the 55D chart."""
from binary312_A255_all_affine_template_quadratic import *
from pysat.card import CardEnc,EncType
def run(opt):
    U,H,_=axes();M=[U[q]for q in 'uv'];T=load_all()[0];assert exact(T)==target
    Q=json.loads(Path('binary312_A255_all_affine_nonzero_five_result.json').read_bytes())['results']; J={}
    for q in Q:
        h=q['axis']
        for r in q['joint']:J.setdefault((h,r['value']),set()).update(r['slots'])
    d,pairs,B,_=qb(T,H);CL=[];XR=[([i+1 for i in bits(w)],0)for w in B.values()]
    n=d
    for i,(a,b)in enumerate(pairs,56):CL.extend([[-i,a+1],[-i,b+1],[i,-a-1,-b-1]])
    aliases={}
    def alias(S):
        nonlocal n
        assert S
        if S.bit_count()==1:return S.bit_length()
        if S not in aliases:n+=1;aliases[S]=n;XR.append(([i+1 for i in bits(S)]+[n],0))
        return aliases[S]
    sels={};eqs={}
    for (h,v),slots in sorted(J.items()):
        n+=1;s=n;sels[s]=(h,v)
        Bs=[]
        for i in sorted(slots):
            n+=1;g=n;Bs.append(g)
            for k,(b,w)in enumerate(zip(M[h][i],H[h][i])):
                r=(b^v>>k)&1
                if w:
                    t=alias(w);CL.append([-g,t if r else -t])
                elif r:CL.append([-g])
        F=CardEnc.atleast(lits=Bs,bound=5,top_id=n,encoding=EncType.seqcounter)
        n=max(n,F.nv)
        CL.extend([[-s]+c for c in F.clauses])
    CL.append(list(sels))
    Xfmt=['x'+str(L[0] if r else -L[0])+' '+' '.join(str(x)for x in L[1:])+' 0\n'for L,r in XR]
    crm='../astra-F/sat-local/cms/build/cryptominisat5'
    tmp=opt.output.with_suffix('.xcnf');log=opt.output.with_suffix('.solver.log');V=[];status=None
    for k in range(opt.models):
        with tmp.open('w')as f:
            print('p cnf',n,len(CL)+len(XR),file=f)
            for c in CL:print(*c,0,file=f)
            f.writelines(Xfmt)
        with log.open('w')as w:
            try:res=subprocess.run([crm,'--maxtime',str(opt.limit),'--verb','0',str(tmp)],stdout=w,stderr=w,timeout=opt.limit+8)
            except subprocess.TimeoutExpired:print('timeout',flush=True);break
        if res.returncode!=10:
            print('stop',res.returncode,flush=True)
            status=False if res.returncode==20 else None
            break
        A={int(x)for l in log.read_text().splitlines()if l.startswith('v ')for x in l.split()[1:]if int(x)>0}
        z=sum(1<<(i-1)for i in A if i<=55);F=model(z,T,H);assert exact(F)==target
        sg={(h,v):[i for i,t in enumerate(F) if t[h]==v]for s,(h,v) in sels.items()if s in A}
        assert sg and min(map(len,sg.values()))>=5
        G0=reduce(F);assert exact(G0)==target
        val=dict(point=hex(z),groups=[(h,v,slots)for (h,v),slots in sg.items()],products=len(G0),raw_scheme=F)
        V.append(val)
        print(k,'point',hex(z),'groups',val['groups'],'after merges',len(G0),flush=True)
        if len(G0)<313:
            V[-1]['actual_rank_reduction']=sorted(G0);break
        for s,e in sels.items():
            if e in sg:CL.append([-s])
    opt.output.write_text(json.dumps(dict(palettes=len(sels),vars=n,xors=len(XR),models=V,exhausted=bool(status is False)),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--models',type=int,default=16);P.add_argument('--limit',type=int,default=40);run(P.parse_args())
