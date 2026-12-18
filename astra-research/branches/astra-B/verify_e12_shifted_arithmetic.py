"""Independent Q(m) check of every degree>=2 shift used in the E12 budget."""
from pathlib import Path
from collections import Counter
import sys,json
E=Path('../astra-E').resolve();sys.path.insert(0,str(E))
import five_cut_symbolic as z
from sympy import sympify
K=z.K;t=z.t

def as_key(x):return x[0],tuple(x[1]),x[2]
def R(q):return K.from_expr(sympify(q))
def Q(a):return (K.one/3 if a in (0,3) else -K.one/3)

def check():
 data=json.loads((E/'five-cut-symbolic-relations.json').read_text());coef={x['factor']:{as_key(v):R(s) for v,s in x['relation']} for x in data if 'relation' in x};assert set(coef)=={0,2}
 file=json.loads(Path('E12-SHIFTED-TABLE-BUDGET.json').read_text());used=Counter();seen=Counter()
 for proof in file['proof']:
    side=proof['side'];cover={tuple(x) for x in proof['cover']};used[side]=len(cover);Q0=coef[side]
    for tag in z.alltype():
        kind,V,b=z.decode(tag);d=len(z.vs(*V));coef0=Q0.get((kind,V,b),K.zero)
        if d<2:continue
        if kind in ('triangle','triangle_cube'):
            if kind=='triangle_cube':rr=[(b,V[s],V[(s+1)%3],1) for s in range(3)]
            else:
                L=V[-side:]+V[:-side] if side else V;a,c=(2,1) if b==0 else (1,2)
                rr=[(b,L[0],L[1],-1),(a,L[1],L[2],1),(c,L[2],L[0],1)]
            lam=(1 if b==0 else -1)*(-t if -1 in V else K.one) if side==0 else K.one
            drift=sum((s*Q(j) for j,u,v,s in rr if u>=6 and v>=6 and side==0),K.zero)
            if lam*drift!=-coef0:
                assert d==2
                needed=-coef0/lam-drift;attempt=[]
                for j,u,v,s in rr:
                    if (u>=6)==(v>=6):continue
                    k=(1,int(v),j,str(needed/s)) if u>=6 else (0,int(u),j,str(needed/s))
                    if k in cover:attempt.append(s*R(k[3]))
                assert attempt and lam*(drift+attempt[0])==-coef0
            seen[side,kind,d]+=1
        elif kind=='edge':
            assert d==2
            # Independent formal pivot-coefficient arithmetic: the four adjusted
            # off-diagonal entries in each direction drift by +/-1/3 in role 0.
            a,c0,c,d0=[Q(x) if side==0 else K.zero for x in range(4)]
            ap,bp,cp,dp=a,c0,c,d0
            g_plain=K.zero;H0=H3=K.zero;ui=uj=K.zero # original H restored by row/col aggregate correction
            ggT=K(7)/6 if side==0 else -K.one/2;ggPi=K.one/3 if side==0 else K.zero
            pi=c0+cp-ggPi
            tp=((-c-d0,c0+d0,2*(dp+ggT-H3)), (c+d0,pi,bp+dp+a+c+ui),
                (a+c,2*(ap+ggT-H0),a+c0), (-a-c,ap+bp+c+d0+uj,pi))
            q,s=divmod(b,3);assert tp[q][(s+side)%3]==-coef0,((kind,V,b),coef0,tp[q][(s+side)%3]);seen[side,kind,d]+=1
        else:raise AssertionError((kind,V,b))
 assert used=={0:28,2:4}
 D=dict(symbolic_tag_checks=[(list(k),v) for k,v in sorted(seen.items())],total=sum(seen.values()),covers=dict(used),exact_in='Q(m)')
 Path('E12-SHIFTED-TABLE-INDEPENDENT-AUDIT.json').write_text(json.dumps(D,indent=2)+'\n');print(D)
if __name__=='__main__':check()
