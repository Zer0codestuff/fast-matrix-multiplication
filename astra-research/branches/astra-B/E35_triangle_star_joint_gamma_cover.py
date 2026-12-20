"""Exact bitset joint coverage of independent closing Gammas on a fixed physical chart."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
import sys,json,time
from E35_odd_triangle_star_potential_materialize import run as produce

def run(d,s,w,u,one=False,b_rows=0):
    t0=time.monotonic();kw=dict(analytic_pairs=True,c_only=True,cohort=True,cohort_width=w,b_band=u,one_defect=one,b_rows=b_rows,all_gamma=True)
    D=produce(d,s,return_tapes=True,**kw);S=D['shape'];raw=D['potential_maps'];C=D['all_gamma'];I={j:g for g,j in D['raw_index'].items()}
    assert set(C)=={0,1,2}
    sets=[]
    for k in range(3):
        fixed=0;z=defaultdict(list)
        for j,(A,g) in enumerate(zip(raw[k],C[k],strict=True)):
            if not g:
                if not A:fixed|=1<<j
            else:
                x=tuple((i,-v/g)for i,v in sorted(A.items()));z[x].append(j)
        print(k,'group sizes',sorted(Counter(map(len,z.values())).items()),flush=True)
        sets.append((fixed,z))
    X=sets[0][0]|sets[1][0]|sets[2][0]
    # The genuinely variable score only includes rows not already killed
    # by any fixed zero factor. Tiny support + fewer new forms breaks ties.
    V=[]
    for fixed,W in sets:
        opt=[]
        for u,L in W.items():
            B=sum(1<<j for j in L)&~X
            opt.append((B.bit_count(),B,u))
        opt.sort(key=lambda t:(-t[0],len(t[2]),t[2]));V.append(opt)
    count=0;mx=(0,0,(),());m12=V[1][0][0]+V[2][0][0]
    best_k=defaultdict(int)
    for r,A,a in V[0]:
        if r+m12<mx[0]:break
        for t,B,b in V[1]:
            M=A|B;sc=M.bit_count()
            if M.bit_count()+V[2][0][0]<mx[0]:
                if r+t+V[2][0][0]<mx[0]:break
                continue
            for yy,C0,c in V[2]:
                if sc+yy<mx[0]:break
                q=(M|C0).bit_count();C1=len(a)+len(b)+len(c);count+=1
                P=tuple((k,V0)for k,V0 in enumerate((a,b,c))if V0)
                if (q,-C1)>(mx[0],-mx[1]):
                    mx=(q,C1,P,(A,B,C0));print('cover',q,C1,len(P),time.monotonic()-t0,flush=True)
    before=len(I)-(X.bit_count()+mx[0]);bound=before-2*(s*(s-1)*(s-2)//6)
    R0=dict(shape=S,d=d,s=s,w=w,u=u,one_defect=one,b_rows=b_rows,original_after_single_gamma=D['source']['rank'],fixed_already_killed=X.bit_count(),variable_covered=mx[0],candidate_raw=before,candidate_after_face_bound=bound,exhaustive_group_combinations_considered=count,formulas={k:[(i,str(v))for i,v in W]for k,W in mx[2]},choice_kills=[[I[j]for j in range(len(I))if W>>j&1]for W in mx[3]],seconds=time.monotonic()-t0)
    name='x'.join(map(str,S))+f'_m{bound}_Q_B-E35-JOINT-GAMMA-COVER-s{s}-w{w}-u{u}-br{b_rows}'
    Path(name+'-sweep.json').write_text(json.dumps(R0,indent=2)+'\n');print({k:v for k,v in R0.items()if k not in ('formulas','choice_kills')},flush=True)
    if bound>=D['source']['rank']-1:return
    # Replay every coefficient from the jointly changed physical forms.
    Z=produce(d,s,return_tapes=True,gamma_override=dict(mx[2]),**kw)
    assert Z['source']['rank']<=bound
    print('physical joint Gamma',Z['archive'],flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:5]),'--one-defect'in sys.argv,next((int(v.split('=')[1])for v in sys.argv if v.startswith('--b-rows=')),0))
