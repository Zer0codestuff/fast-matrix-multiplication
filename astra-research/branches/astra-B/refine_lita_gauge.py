"""Conjoint exact coordinate descent on rational signal gauges and term weights."""
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction as F
import copy,json,sys,random
from rectangular_cse import load

def run(shape,passes=6,prefix="LITA-GAUGE",clusters=False,joint=False,warm=False,regular=0,penalty=4):
 orig=Path(f'{prefix}-{shape}.json');D=json.loads(orig.read_text());dims,r,Fs,W,fn=load(shape)
 AA=[];g=[];N=[];L=[];P=[];I=[];O=[];J=[];Z=[];base=[];ready=[];C=[];term_uses=[];G=[];M0=[]
 for t,X in enumerate(D['slots']):
    start_tag=D['choices'][t] if warm else 'raw';op=next(opt for opt in reversed(X['gauge_options']) if opt['tag']==start_tag)
    GG={i:F(x) for i,x in op['gauges']};g.append(GG);G.append(GG.copy());AA.append(op['additions'])
    parents={};offs=defaultdict(list);leaves=set();nodes=[]
    for i,rec in X['trace_nodes']:
        nodes.append(i)
        if rec is None:leaves.add(i);parents[i]=[];continue
        R=rec if isinstance(rec[0],list) else zip(rec[::2],rec[1::2]);X0=[(a,abs(F(c))) for a,c in R];parents[i]=X0
        for k,q in X0:offs[k].append((i,q))
    Z.append(X['normalized_output_ids']);M0.append(list(map(F,X.get('output_magnitudes',['1']*r))))
    outs=defaultdict(list)
    for j,k in enumerate(Z[-1]):outs[k].append(j)
    O.append(offs);I.append(parents);J.append(outs);N.append(nodes);L.append(leaves)
    scalars=Counter()
    for i,X0 in parents.items():
        for k,q in X0:
            h=q*GG[i]/GG[k]
            if h!=1:scalars[k,h]+=1
    S0=sum(GG[i]!=1 for i in leaves)
    base.append(op['scalars']-len(scalars)-S0);assert base[-1]>=0
    C.append(scalars)
 TT=[abs(F(w))/(g[0][i]*g[1][j]*g[2][k]*a*b*c) for w,i,j,k,a,b,c in zip(W,*Z,*M0,strict=True)]
 def totals():
    s=[v+len(c)+sum(gg[i]!=1 for i in l) for v,c,gg,l in zip(base,C,g,L)]
    return sum(AA)+sum(s)+sum(w!=1 for w in TT),s,sum(w!=1 for w in TT)
 def price(x):
    if x==1:return 0
    return 1+(penalty if regular and max(x.numerator,x.denominator)>regular else 0)
 def objective():
    return sum(AA)+sum(base)+sum(price(z) for C0 in C for i,z in C0)+sum(price(g[t][i]) for t in range(3) for i in L[t])+sum(price(w) for w in TT)
 initial=totals()[0];start=objective();print('initial',totals(),'objective',start,flush=True)
 def supports(t,i,new):
    old=g[t][i];vi=g[t];cun=C[t];dd=Counter()
    for k,q in I[t][i]:
        h1=q*old/vi[k];h2=q*new/vi[k]
        if h1!=1:dd[k,h1]-=1
        if h2!=1:dd[k,h2]+=1
    for k,q in O[t][i]:
        h1=q*vi[k]/old;h2=q*vi[k]/new
        if h1!=1:dd[i,h1]-=1
        if h2!=1:dd[i,h2]+=1
    reduction=0
    if i in L[t]:reduction+=price(old)-price(new)
    for key,v in dd.items():
        x=cun[key];assert x+v>=0
        reduction+=((x>0)-(x+v>0))*price(key[1])
    terms=[(j,TT[j]*old/new) for j in J[t][i]]
    reduction+=sum(price(TT[j])-price(w) for j,w in terms)
    return reduction,dd,terms
 def group(t,ids):
    V=g[t];cun=C[t];terms={j for i in ids for j in J[t][i]};edges=[];options=Counter();lv=L[t]&ids
    for i in ids:
        for k,q in I[t][i]:
            if k not in ids:
                h=q*V[i]/V[k];edges.append((k,h,1));options[1/h]+=1
        for k,q in O[t][i]:
            if k not in ids:
                h=q*V[k]/V[i];edges.append((i,h,-1));options[h]+=1
    for j in terms:options[TT[j]]+=1
    for i in lv:options[1/V[i]]+=1
    options.pop(F(1),None);chosen=None;best=0
    for f,_ in options.most_common(9):
        if any(max((V[i]*f).numerator,(V[i]*f).denominator)>10**5 for i in ids):continue
        diff=Counter();score=0
        for i,h,ex in edges:
            y=h*f if ex==1 else h/f
            if h!=1:diff[i,h]-=1
            if y!=1:diff[i,y]+=1
        for k,d in diff.items():
            xx=cun[k];assert xx+d>=0
            score+=((xx>0)-(xx+d>0))*price(k[1])
        score+=sum(price(TT[j])-price(TT[j]/f) for j in terms)
        score+=sum(price(V[i])-price(V[i]*f) for i in lv)
        if score>best:best=score;chosen=f,diff
    if not chosen:return 0
    f,dd=chosen;cun.update(dd)
    for key in dd:
        if cun[key]==0:del cun[key]
    for j in terms:TT[j]/=f
    for i in ids:V[i]*=f
    return best
 def group_pass(t):
    seen=set();V=g[t];hits=0;gain=0
    nearby={i:set() for i in N[t]}
    for i in N[t]:
        for k,c in I[t][i]:nearby[k].add(i);nearby[i].add(k)
    q=N[t].copy();rng.shuffle(q)
    for i in q:
        passsets=[frozenset((i,j)) for j in sorted(nearby[i]) if j>i]
        nn=[j for j in nearby[i] if len(nearby[j])<=7 and any(c*V[i]==V[k] for k,c in I[t][i] if k==j) or any(c*V[k]==V[i] for k,c in O[t][i] if k==j)]
        if 2<=len(nn)<=9:
            kk={i,*nn};passsets.extend([frozenset(kk),frozenset(kk|{k for j in nn for k in nearby[j] if len(nearby[k])<=3})])
        for ids in passsets:
            if ids in seen or len(ids)>18:continue
            seen.add(ids);benefit=group(t,ids)
            if benefit:hits+=1;gain+=benefit
    return hits,gain
 def local_values(t,i):
    g0=g[t][i];out={F(1),G[t][i]/g0,F(1)/g0}
    out.update(g[t][k]/c/g0 for k,c in I[t][i]);out.update(g[t][k]*c/g0 for k,c in O[t][i]);return out
 def joint_pass():
    key=set();stop=0;gain=0
    schedule=list(range(r));rng.shuffle(schedule)
    for j in schedule:
        for t,s in ((0,1),(0,2),(1,2)):
            a,b=Z[t][j],Z[s][j];xy=t,s,a,b
            if xy in key:continue
            key.add(xy);old1=g[t][a];old2=g[s][b]
            local1,local2=local_values(t,a),local_values(s,b)
            common=set(J[t][a])&set(J[s][b]);ratios={F(1),*(TT[k] for k in common)}
            cands={(v,w/v) for v in local1 for w in ratios}|{(w/v,v) for v in local2 for w in ratios}
            best=0;pick=None
            for u,v in sorted(cands):
                if u==1 or v==1:continue
                x=old1*u;y=old2*v
                if max(x.numerator,x.denominator,y.numerator,y.denominator)>10**5:continue
                s1,d1,ww1=supports(t,a,x);s2,d2,ww2=supports(s,b,y)
                update=dict(ww1);update.update(ww2);diff=0
                for k in common:
                    w=TT[k];w1=w/u;w2=w/v;w3=w1/v;update[k]=w3
                    diff+=price(w1)+price(w2)-price(w)-price(w3)
                score=s1+s2+diff
                if score>best:best=score;pick=x,y,d1,d2,update
            if pick is None:continue
            x,y,d1,d2,updates=pick
            for ph,dd in ((t,d1),(s,d2)):
                C[ph].update(dd)
                for u in dd:
                    if C[ph][u]==0:del C[ph][u]
            for k,v in updates.items():TT[k]=v
            g[t][a]=x;g[s][b]=y;stop+=1;gain+=best
    return stop,gain
 all_coords=[(t,i) for t,nodes in enumerate(N) for i in nodes]
 rng=random.Random(44);recent=[]
 for _ in range(passes):
    rng.shuffle(all_coords);gain=0;edits=0
    for t,i in all_coords:
        old=g[t][i]; u={F(1),G[t][i]}
        u.update(g[t][k]/c for k,c in I[t][i]);u.update(g[t][k]*c for k,c in O[t][i]);u.update(TT[j]*old for j in J[t][i])
        u.discard(old)
        chosen=None;benefit=0
        for new in sorted(u):
            if max(new.numerator,new.denominator)>10**5:continue
            v=supports(t,i,new)
            if v[0]>benefit:chosen=(new,v);benefit=v[0]
        if chosen is None:continue
        new,(v,d,T)=chosen;assert benefit==v;C[t].update(d)
        for key in d:
            if C[t][key]==0:del C[t][key]
        for j,w in T:TT[j]=w
        g[t][i]=new;gain+=v;edits+=1
    if clusters and (_%2==1 or not edits):
        group_stats=[group_pass(t) for t in range(3)]
        edits+=sum(a for a,b in group_stats);gain+=sum(b for a,b in group_stats)
        print("clusters",group_stats,flush=True)
    if joint and (_%2==1 or not edits):
        a,b=joint_pass();edits+=a;gain+=b;print("joint",a,b,flush=True)
    recent.append((edits,gain));print('pass',_,edits,gain,totals(),'objective',objective(),flush=True)
    assert objective()==start-sum(x for _,x in recent) and (regular or objective()==totals()[0])
    if not edits:break
 total,sc,term=totals()
 for t,X in enumerate(D['slots']):
    X['gauge_options'].append(dict(tag='joint-descent' if joint else 'descent',additions=AA[t],scalars=sc[t],gauges=[(i,str(v)) for i,v in sorted(g[t].items())],output_gauges=[str(g[t][i]*f) for i,f in zip(Z[t],M0[t],strict=True)]))
 D.update(choices=['joint-descent' if joint else 'descent']*3,best_linear_mix=total,adjusted_weight_count=term,starting_linear=initial,coordinate_descent=recent,regularization_cap=regular,weighted_objective=objective())
 Path(f'{f"REG{regular}-" if regular else "JOINT-" if joint else "BLOCK-" if clusters else "REFINE-"}{prefix}-{shape}.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 6,sys.argv[3] if len(sys.argv)>3 else "LITA-GAUGE", "--clusters" in sys.argv, "--joint" in sys.argv, "--warm" in sys.argv, next((int(s.split("=")[1]) for s in sys.argv if s.startswith("--reg=")),0))
