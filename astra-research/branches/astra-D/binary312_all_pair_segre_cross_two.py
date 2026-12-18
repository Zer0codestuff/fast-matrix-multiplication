from binary312_all_pair_segre import *
import binary312_pair_dep as Dep
from itertools import combinations
def run(opt):
    A=load_all()[0];assert exact(A)==target;n=len(A)
    Dep.QS=[Dep.Quotient([Dep.pair(t,h) for t in A]) for h in range(3)]
    result=[];hist=Counter();new_pool=set(A)
    for h in range(3):
        R=[tuple(map(int,l.split())) for l in Path(f'binary312_all_pair_segre_global_{h}.txt').read_text().splitlines()]
        for u0,v0,*l in R:
            z=sum(x<<(64*j) for j,x in enumerate(l));slot=list(bits(z))
            if len(slot)==1:continue
            for g in slot:
                B=apply(A,slot,h,(u0,v0),g);new=set(B)-set(A)
                E=frozenset([t for j,t in enumerate(A) if j not in slot]+B)
                assert len(E)==313
                new_pool.update(t for t in B if all(t))
                group=defaultdict(list)
                for t in E:
                    for m,i in enumerate(t):
                        group[m,i].append(t)
                for (m,x),L in group.items():
                    if len(L)==1 or m==h:continue
                    p,q=(m+1)%3,(m+2)%3
                    for a,b in combinations(sorted(L),2):
                        if opt.incident and not(a in new or b in new):continue
                        for case in range(2):
                            u,v=list(a),list(b)
                            if case==0:u[p]^=v[p];v[q]^=u[q]
                            else:v[p]^=u[p];u[q]^=v[q]
                            K=(E-{a,b})|{tuple(u),tuple(v)}
                            new_pool.update(t for t in (tuple(u),tuple(v)) if all(t))
                            k=None
                            if len(K)<313 or not(all(u)and all(v)):
                                red=reduce(list(E-{a,b})+[tuple(u),tuple(v)])
                            else:
                                k=Dep.check(K,A);red=k and k[-1]
                            hist[h,m,len(slot)]+=1
                            if red is not None:
                                assert len(red)<313 and exact(red)==target
                                print('FOUND',h,m,len(slot),len(red),flush=True)
                                result.append(dict(initial_axis=h,first_slots=slot,pivot=g,follow_axis=m,next_flip=[a,b,case],size=len(red),new=sorted(red)))
                                if opt.stop:break
                        if result and opt.stop:break
                    if result and opt.stop:break
                if result and opt.stop:break
            if result and opt.stop:break
        print('axis',h,'tests',sum(v for k,v in hist.items() if k[0]==h),flush=True)
        if result and opt.stop:break
    opt.output.write_text(json.dumps(dict(hist=[[*k,v]for k,v in sorted(hist.items())],candidates=result,new_pool=sorted(new_pool)),indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('--incident',action='store_true');p.add_argument('--stop',action='store_true')
    run(p.parse_args())
