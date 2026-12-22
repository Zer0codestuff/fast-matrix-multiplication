import itertools
import json
from fractions import Fraction
from pathlib import Path

# s=(parameter), Xi ranges over all dth roots.  A=(1,s*Xi), U_r=(s*Xi)^r,
# V_c=(s*Xi)^(-c)/d.  Trace averages Xi^h by h mod d.
def sum_cyclotomic(d, k, row, col):
    exponent = k + row - col
    return {exponent: Fraction(1)} if exponent % d == 0 else {}

def companion_expected(d, k, row, col):
    if k == 0 and row == col:
        return {0: Fraction(1)}
    if k == 1 and col == row + 1:
        return {0: Fraction(1)}
    if k == 1 and row == d-1 and col == 0:
        return {d: Fraction(1)}
    return {}

def check(d):
    count=0
    for k,row,col in itertools.product(range(2),range(d),range(d)):
        assert sum_cyclotomic(d,k,row,col)==companion_expected(d,k,row,col)
        count+=1
    # Squared Hilbert amplitude for one atom:
    # (1+s²)(∑s^(2r))(∑s^(-2c))/d².  Distinct factors share
    # amplitude since all phases have modulus one.
    norm2={}
    for k,row,col in itertools.product(range(2),range(d),range(d)):
        power=2*(k+row-col)
        norm2[power]=norm2.get(power,Fraction(0))+Fraction(1,d*d)
    b=d-1
    a=d
    assert min(norm2)==-2*b and norm2[-2*b]==Fraction(1,d*d)
    gamma=Fraction(b,a)
    graph_power=2+2/gamma
    assert Fraction(2*graph_power.denominator,graph_power.numerator-2*graph_power.denominator)==gamma
    return dict(d=d, coeffs=count, bias_order=a, atom_pole=b, exponent=str(gamma),
                amplitude_leading=str(Fraction(1,d)), y_graph_power=str(graph_power))

def centered():
    n=0
    residual_count=0
    for i,j,k in itertools.product(range(2),repeat=3):
        h=i+j+k
        # ((e0+s e1)^⊗3 - (e0-s e1)^⊗3)/(2s)
        got=Fraction(1-(-1)**h,2)
        exp=h-1
        effective={exp:got} if got else {}
        expected={0:Fraction(1)} if h==1 else {2:Fraction(1)} if h==3 else {}
        assert effective==expected
        residual_count+=bool(h==3 and got)
        n+=1
    assert residual_count==1
    norm2={}
    for bits in itertools.product(range(2),repeat=3):
        power=2*sum(bits)-2
        norm2[power]=norm2.get(power,Fraction(0))+Fraction(1,4)
    assert min(norm2)==-2 and norm2[-2]==Fraction(1,4)
    return dict(coeffs=n,bias_order=2,atom_pole=1,exponent="1/2",amplitude_leading="1/2")

res={"centered_real":centered(),"cyclotomic":[check(d) for d in range(2,19)],"status":"PASS"}
res["coefficient_tests"]=res["centered_real"]["coeffs"]+sum(x["coeffs"] for x in res["cyclotomic"])
Path(__file__).with_name("result.json").write_text(json.dumps(res,indent=2)+"\n")
print(res["status"],res["coefficient_tests"],"coefficient identities")
