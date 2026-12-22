"""Finite exact cover for three common six-cycle pair quotients when residual marginals are all seven."""
from pathlib import Path
import itertools as it,json,collections as co,time
import sympy as sp
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables,norm
from fmm_a1334_independent_spectral_pin_replay import readtensor

pairs=[(0,1),(0,2),(1,2)]
def setup():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);R=tables()
 J=json.loads(Path('FMM-A1385-joint-six-cycle-pair-quotient-geometry-result.json').read_text())['pair']
 Q0=[sp.Matrix([u for u,*v in R[h]]).nullspace()for h in range(3)]
 U=[None]*3
 for a in J:
    for h,I in zip(a['axes'],a['pivots']):
        q=[Q0[h][i]for i in I]
        assert U[h] is None or U[h]==q;U[h]=q
 A=[U[0][0],U[0][1],U[0][0]-U[0][2]];B=[U[1][1],U[1][2],U[1][0]];C=[U[2][0],U[2][2],U[2][1]]
 V=[A,B,C];D={}
 for h,g in pairs:
    W=project(project(T,h,V[h]),g,V[g]);b=3-h-g
    X=co.defaultdict(lambda:sp.zeros(9,1))
    for t,z in W.items():X[t[h],t[g]][t[b]]=z
    assert len(X)==6 and sp.Matrix.hstack(*X.values()).rank()==6
    D[h,g]=dict(X)
 return V,D

def main():
 V,D=setup();edges=[];flags=[]
 for p,(h,g) in enumerate(pairs):
    b=3-h-g
    for (i,j),A in sorted(D[h,g].items()):
        v=sum((int(bool(w.dot(A)))<<k)for k,w in enumerate(V[b]))
        edges.append((p,i,j));flags.append((b,norm(A),v))
 E={z:i for i,z in enumerate(edges)};types=[]
 for B in it.product(range(8),repeat=3):
    K=[tuple(i for i in range(3)if v>>i&1)for v in B]
    Z=[(p,i,j)for p,(h,g)in enumerate(pairs)for i,j in it.product(K[h],K[g])]
    if any(v not in E for v in Z):continue
    e=sum(1<<E[v]for v in Z)
    types.append((B,e,tuple(int(v==0)for v in B)))
 print('box types',len(types),flush=True)
 types.sort(key=lambda t:(-t[1].bit_count(),-sum(t[0])))
 Good=[];count=co.Counter();MAX=1000
 allE=(1<<len(E))-1
 def leaf(J):
    for h in range(3):
        m=[types[k][0][h]for k in J];N=co.Counter(m)
        phaseA=(N[0]==0 and N[1]==2 and N[2]>=1 and N[4]>=1 and not any(k&1 and k!=1 for k in m))
        phaseB=(N[1]>=2 and N[2]>=2 and N[4]>=2)
        if not (phaseA or phaseB):return
    cnt=[0]*len(E)
    for k in J:
        for i in range(len(E)):
            if types[k][1]>>i&1:cnt[i]+=1
    lines=[dict()for _ in range(3)]
    for s,k in enumerate(J):
        B,e,_=types[k]
        seen={}
        for i,(h,w,q)in enumerate(flags):
            if (e>>i&1)and cnt[i]==1:
                if B[h]!=q:return
                if h in seen and seen[h]!=w:return
                if w in lines[h]and lines[h][w]!=s:return
                seen[h]=w;lines[h][w]=s
    count['passes_unique']+=1
    Good.append([types[k][0]for k in J])
 def rec(J,t,v,zeros):
    left=7-len(J);count['nodes']+=1
    if not left:
        if v==allE:
            count['covers']+=1;leaf(J)
        return
    if len(Good)>=MAX:return
    if (allE^v).bit_count()>5*left:return
    for k in range(t,len(types)):
        B,e,Z=types[k]
        q=tuple(a+b for a,b in zip(zeros,Z))
        if max(q)>1:continue
        J.append(k);rec(J,k,v|e,q);J.pop()
 rec([],0,0,(0,0,0))
 print(count,'saved',len(Good),flush=True)
 with Path('FMM-A1393-character-filtered-central-box-cover-result.json').open('x')as file:
    json.dump(dict(types=len(types),edges=edges,counts=count,survivors=Good,truncated=len(Good)>=MAX),file)
if __name__=='__main__':main()
