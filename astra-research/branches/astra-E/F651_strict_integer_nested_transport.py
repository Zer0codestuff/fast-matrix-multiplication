from fractions import Fraction as Q
import json
from F650_strict_integer_arming_and_fiber_transfer import T,Invalid,e,add,sub,times,scale,tkey,put

z,x,y,w=e(0),e(1),e(2),e(3)
a=add(x,y);b=sub(x,y); c=add(times(2,x),times(3,y))
c1=add(x,times(2,y)); c2=y
Z=(z,z,z)
P1,P2=(x,z,e(13)),(y,z,e(14))
Q1,Q2=(z,x,e(15)),(z,y,e(16))
H1,H2=(a,b,c1),(add(times(2,x),y),y,c2)
mainstock,helpstock=Q(11),Q(13)
locked=[Z,P1,P2,Q1,Q2,H1,H2,(y,sub(x,z),w)]
canonical=locked+[scale(q,Z) for q in (mainstock,-mainstock,helpstock,-helpstock)]

def plan(ex1,ex2):
    T0=T(canonical); m,h=mainstock,helpstock
    for _ in range(ex1):T0.double_stock(Z,m);m*=2
    for _ in range(ex2):T0.double_stock(Z,h);h*=2
    M=Z
    use=0
    def main(D,k,l,d):
        nonlocal M
        M=T0.shift_stock_pair(M,m,D,k,l,add(M[l],d))
    def helper(H,D,k,l,d):
        return T0.shift_stock_pair(H,h,D,k,l,add(H[l],d))
    def Ato(H,n1,n2):
        for _ in range(n1):H=helper(H,P1,1,0,x)
        for _ in range(n2):H=helper(H,P2,1,0,y)
        return helper(H,Z,1,0,times(-1,z))
    def borrow(n1,n2,Hsource,d,sgn,k=0,l=2):
        nonlocal use
        old=len(T0.trace); H=Ato(Z,n1,n2)
        if Hsource:
            H=helper(H,Hsource,0,2,d)
            H=helper(H,Z,1,2,times(-1,z))
            if n1==2:H=helper(H,P1,1,0,times(-1,x))
        reverse=T0.trace[old:]
        main(put(H,3-k-l,times(h,H[3-k-l])),k,l,times(sgn,d))
        for op in list(reversed(reverse)):T0.move(*op)
        use+=1
        assert tkey(scale(h,Z)) in T0.keys and tkey(scale(-h,Z)) in T0.keys

    main(Q1,0,1,x);main(Q2,0,1,times(-1,y));main(Z,0,1,times(-1,z))
    borrow(1,0,None,x,1,k=2,l=0)
    borrow(0,1,None,y,1,k=2,l=0)
    main(Z,2,0,times(-1,z))
    borrow(1,1,H1,c1,1)
    borrow(1,1,H1,c1,1)
    borrow(2,1,H2,c2,-1)
    borrow(1,1,None,z,-1)
    assert M==(a,b,c)
    # Halve the unused helper stock with the exact strict inverse of each
    # doubling. Keep the main pair fixed off the canonical Z ray.
    for _ in range(ex2):
        u=(z,z,e(0))
        v=(z,times(-2,z),e(0))
        u=put(u,2,times(h,z))
        v=put(v,2,times(h/2,z))
        T0.move(u,v,0,2,-1)
        h/=2
    relative=set(map(tkey,locked+[scale(h,Z),scale(-h,Z),scale(m,M),scale(-m,M)]))
    assert set(T0.keys)==relative and h==helpstock
    n=len(T0.trace)
    for op in list(reversed(T0.trace)):T0.move(*op)
    assert set(T0.keys)==set(map(tkey,canonical))
    return dict(main_dyadic_exponent=ex1,helper_dyadic_exponent=ex2,borrowed_helper_routes=use,
                exact_forward_integer_unit_edges=n,exact_inverse_integer_unit_edges=len(T0.trace)-n,
                transported_A=a,transported_B=b,transported_C=c)

if __name__=='__main__':
    out=[]
    for i in range(2,6):
        for j in range(2,6):
            try:out.append(plan(i,j))
            except Invalid:continue
    assert len(out)>=8
    for r in out:
        for l in ('A','B','C'):
            r['transported_'+l]={k:int(v) for k,v in r['transported_'+l].items()}
    print(json.dumps(dict(cases=len(out),forward_edges=sum(r['exact_forward_integer_unit_edges'] for r in out),results=out),indent=2,sort_keys=True))
