"""Exact sparse integer replay of the replicated probe: test-only base edge."""
from collections import defaultdict
from itertools import product

def L(a,b,t=1):
    out=a.copy()
    for x,y in b.items():
        out[x]=out.get(x,0)+t*y
        if not out[x]:del out[x]
    return out

def book(H,u,T=None,B=None,S=None):
    if T is None:T=[-1]*H
    if B is None:B=[0]*H
    if S is None:S=[0]*H
    names=['k','l']+[f'{j}{i}' for i in range(H) for j in ('J','L','M')]
    X={j:{} for j in names};Y={j:{} for j in names}
    X['k']['aE']=X['l']['aE']=1
    Y['k']={'tk':1,**({'d':1} if u else {})}
    Y['l']={'tl':1,**({'d':1} if not u else {})}
    stars=[('y','k','d'),('y','l','d')]
    for i in range(H):
        J,L_,M=f'J{i}',f'L{i}',f'M{i}'
        a,z,p,b,w=[f'{j}{i}' for j in ('a','z','p','b','w')]
        X['k'].update({a:1,z:1})
        X[J].update({a:-1,**({z:T[i]} if T[i] else {}),**({p:S[i]} if S[i] else {})})
        X[L_].update({a:1,**({p:-S[i]} if S[i] else {})})
        X[M].update({**({z:-T[i]} if T[i] else {})})
        Y[J].update({w:1,**({'d':u} if u else {}),**({b:B[i]} if B[i] else {})})
        Y[L_].update({w:1,**({b:B[i]} if B[i] else {})})
        Y[M][w]=1
        stars.extend([('y',J,'d'),('y',J,b),('y',L_,b),('x',J,z),('x',M,z),('x',J,p),('x',L_,p)])
    out={('act',J):[{J:1,**X[J]},{J:1,**Y[J]},{'0':1}] for J in names}
    for st in stars:
        side,J,j=st
        if side=='y':a,b,v={J:1},{j:1},Y[J].get(j,0)
        else:a,b,v={j:1},{J:1},X[J].get(j,0)
        out[st]=[a,b,{st:1,**({'0':-v} if v else {})}]
    return out

def total(book):
    out=defaultdict(int)
    for a,b,c in book.values():
        for (i,p),(j,q),(h,t) in product(a.items(),b.items(),c.items()):
            out[i,j,h]+=p*q*t
    return {i:v for i,v in out.items() if v}

def run(H):
    T=[-1]*H; beta=[0]*H; ss=[0]*H
    V=book(H,1,T,beta,ss); target=total(V);steps=0
    def check():
        for aa in V.values():
            assert all(a and all(abs(x)<=1 for x in a.values()) for a in aa)
        assert total(V)==target
    def shear(i,j,s,change,dual,common):
        nonlocal steps
        assert V[i][common]==V[j][common]
        V[i][change]=L(V[i][change],V[j][change],s)
        V[j][dual]=L(V[j][dual],V[i][dual],-s)
        check();steps+=1
    def transfer(act,mask,s,change,common):
        nonlocal steps
        assert V[act][common]==V[mask][common]
        V[act][change]=L(V[act][change],V[mask][change],s)
        V[mask][2]=L(V[mask][2],V[act][2],-s)
        check();steps+=1
    def take_y(anchor,aux,col,transfer_sign):
        ac=('act',anchor); mi=('y',anchor,col)
        for J,s in aux: shear(ac,('act',J),s,0,1,2)
        for J,s in aux: shear(mi,('y',J,col),s,0,2,1)
        transfer(ac,mi,transfer_sign,1,0)
        for J,s in reversed(aux): shear(mi,('y',J,col),-s,0,2,1)
        for J,s in reversed(aux): shear(ac,('act',J),-s,0,1,2)
    def take_x(anchor,aux,row,transfer_sign):
        ac=('act',anchor);mi=('x',anchor,row)
        for J,s in aux:shear(ac,('act',J),s,1,0,2)
        for J,s in aux:shear(mi,('x',J,row),s,1,2,0)
        transfer(ac,mi,transfer_sign,0,1)
        for J,s in reversed(aux):shear(mi,('x',J,row),-s,1,2,0)
        for J,s in reversed(aux):shear(ac,('act',J),-s,1,0,2)
    take_y('k',[('l',-1)]+[(f'J{i}',1) for i in range(H)],'d',-1)
    assert V==book(H,0,T,beta,ss)
    for i in range(H):
        take_x(f'J{i}',[(f'M{i}',-1)],f'z{i}',1)
        T[i]=0;assert V==book(H,0,T,beta,ss)
        take_y(f'J{i}',[(f'L{i}',1)],f'b{i}',1)
        beta[i]=1;assert V==book(H,0,T,beta,ss)
        take_x(f'J{i}',[(f'L{i}',-1)],f'p{i}',1)
        ss[i]=1;assert V==book(H,0,T,beta,ss)
    assert H%2==1
    for i in range(1,H,2):
        j0,j1,j2=[('act',f'J{u}') for u in (0,i,i+1)]
        for p,q in ((j1,j2),(j2,j0),(j0,j1)):shear(p,q,1,0,1,2)
    a,b,c=V[('act','J0')]
    assert all(a[f'p{i}']==1 for i in range(H))
    assert all(b[f'b{i}']==(1 if i==0 or i%2 else -1) for i in range(H))
    print("H",H,"exact ternary moves",steps,"tensor coefficients",len(target),"trigger support",len(a),len(b))
for H in (1,3,5):run(H)
