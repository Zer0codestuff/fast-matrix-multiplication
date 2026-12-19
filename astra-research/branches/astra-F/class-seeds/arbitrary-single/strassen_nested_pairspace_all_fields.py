#!/usr/bin/env python3
"""Prove the seven Strassen pairspan lines over every field by integral ideal membership."""
from strassen_nested_pairspace_symbolic import *
from sympy.polys.rings import ring

def check(E,witness,V):
    # Every operation below is in Z[V], with monic divisors only.
    R,*gen=ring(V,sp.ZZ,order='lex')
    G=[];P=[];steps=0
    def add(f):
        nonlocal steps
        g=f.div(G)[1] if G else f
        if not g:return
        if g.LC not in (1,-1):raise ValueError(('nonunit pivot',str(g),[str(h) for h in G]))
        if g.LC==-1:g=-g
        j=len(G);P.extend((i,j) for i in range(j));G.append(g)
    for f in E:add(R.from_expr(f))
    steps=0
    while steps<len(P):
        i,j=P[steps];steps+=1
        f,g=G[i],G[j]
        a,b=f.LM,g.LM
        Q=tuple(max(x,y) for x,y in zip(a,b))
        u=tuple(x-y for x,y in zip(Q,a));v=tuple(x-y for x,y in zip(Q,b))
        add(f*R.term_new(u,1)-g*R.term_new(v,1))
        if G[-1]==R.one:break
    for f in witness:assert not R.from_expr(f).div(G)[1]
    return len(G),steps
if __name__=='__main__':
    Q=json.loads((H/'strassen_nested_pairspace_symbolic.json').read_text());out=[]
    for proof in Q:
      m=proof['mode'];ma,mb=(m+1)%3,(m+2)%3
      B=sp.Matrix([[u*v for u in t[ma] for v in t[mb]] for t in F0])
      pi=B.rref()[1];assert len(pi)==7 and abs(B[:,list(pi)].det())==1
      K=B.nullspace();assert len(K)==9 and all(u.q==1 for w in K for u in w)
      charts=[]
      for d in proof['Q_projective_charts']:
        i,j=d['pivots'];A0=sp.symbols('a1:4');B0=sp.symbols('b1:4')
        V=(*A0[i:],*B0[j:]);A=[0]*i+[1]+list(A0[i:]);C=[0]*j+[1]+list(B0[j:])
        L=[a*b for a in A for b in C];E=[sum(w[k]*z for k,z in enumerate(L)) for w in K]
        G=list(map(sp.sympify,d['basis']))
        if V:
          g,s=check(E,G,V)
        elif G:
          assert any(u in (1,-1) for u in E)
          g,s=1,0
        else:
          assert not any(E);g,s=0,0
        charts.append({'pivots':[i,j],'integral_rows':g,'S_pair_steps':s,'forced_Q_basis':d['basis']})
      print(m,'unimodular minor',pi,'all 16 chart implications over Z',flush=True)
      out.append({'mode':m,'unimodular_minor':pi,'charts':charts})
    (H/'strassen_nested_pairspace_all_fields.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
