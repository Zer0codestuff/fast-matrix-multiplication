from binary312_all_pair_segre import *
import binary312_pair_dep as Dep
from time import time
def scan(opt):
    A=load_all()[0];assert exact(A)==target
    QSB=[Dep.Quotient([Dep.pair(t,h) for t in A]) for h in range(3)]
    Dep.QS=QSB
    MORE=set();out=[];walk_roots=[];good=[]
    for h in opt.axes:
        p=Path(f'binary312_all_pair_segre_global_{h}.txt')
        R=[tuple(map(int,l.split())) for l in p.read_text().splitlines()]
        Y=Counter();repeat=set();n=0;zebra=Counter()
        for u,v,*l in R:
            z=sum(x<<(64*j) for j,x in enumerate(l));slot=list(bits(z))
            assert z not in repeat;repeat.add(z)
            d1,d2=(h+1)%3,(h+2)%3
            q0=outer(u,v,D[d2]);q=0
            for j in slot:q^=Dep.pair(A[j],h)
            assert q and q==q0 and len(slot)>0
            Y[len(slot)]+=1
            if len(slot)==1:continue
            for g in slot:
                K=apply(A,slot,h,(u,v),g);E=frozenset([t for j,t in enumerate(A) if j not in slot]+K)
                if len(E)!=313 or not all(all(t)for t in E):
                    E=reduce(E); assert len(E)<313 and exact(E)==target
                    good.append(dict(h=h,old_slots=slot,pivot=g,method='literal product merge',scheme=sorted(E)))
                w=Dep.check(E,A)
                if w:
                    i,relation,F=w;assert exact(F)==target
                    good.append(dict(h=h,old_slots=slot,pivot=g,method='arbitrary pair dependence',dependent_axis=i,dependent=relation,scheme=sorted(F)))
                MORE.update(K)
                n+=1
                patch=sum(j>=275 for j in slot)
                zebra[patch,len(slot)-patch]+=1
                if patch:walk_roots.append(dict(h=h,slots=slot,pivot=g,new=K))
        print(h,sorted(Y.items()),'new bases',n,'solutions',len(good),'mixed',sorted(zebra.items()),flush=True)
        assert Y[1]==313
        out.append(dict(h=h,support_histogram=sorted(Y.items()),substitutions=n,patch_and_native_histogram=[[*k,v]for k,v in sorted(zebra.items())]))
    RES=dict(axes=out,baseline_count=313,winning=good,new_pool=sorted(MORE|set(A)),patch_touching_subs=walk_roots)
    opt.output.write_text(json.dumps(RES,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('--axes',nargs='+',type=int,default=[0,1,2]);scan(p.parse_args())
