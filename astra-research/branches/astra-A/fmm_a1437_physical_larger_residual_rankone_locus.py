"""Exact native-rank-one locus for the largest marginal of physical two-plus cores."""
from pathlib import Path
import itertools as it,json,time
import sympy as sp

def main():
 H=json.loads(Path('FMM-A1431-physical-thirteen-packet-cores-result.json').read_text());R=[]
 for idx in (11,12,10,13):
    F=next(a for a in H if a['packet_count']==idx);d=F['peeled_shape']
    h=d.index(max(d));a,b=(h+1)%3,(h+2)%3;n=d[h];X={tuple(t):sp.Rational(v)for t,v in F['peeled']};x=sp.symbols('x:'+str(n))
    M=sp.zeros(d[a],d[b]);A=sp.zeros(d[h],d[a]*d[b])
    for t,v in X.items():M[t[a],t[b]]+=x[t[h]]*v;A[t[h],t[a]*d[b]+t[b]]=v
    assert A.rank()==n
    E={}
    for i,j in it.product(it.combinations(range(M.rows),2),it.combinations(range(M.cols),2)):
        z=sp.expand(M[i[0],j[0]]*M[i[1],j[1]]-M[i[0],j[1]]*M[i[1],j[0]])
        if z:
            p=sp.Poly(z,*x).monic().as_expr()
            E.setdefault(p,dict(rows=i,cols=j))
    G=sp.groebner(sorted(E,key=str),*x,domain=sp.QQ,order='grevlex')
    L=list(map(sp.sqf_part,G.exprs));killed=set();expanded=[]
    while True:
        u={z for z in L if isinstance(z,sp.Symbol)}
        if not u:break
        killed|=u
        L=[sp.sqf_part(z)for p in L if (z:=sp.expand(p.subs(dict.fromkeys(u,0))))]
    print(idx,d,'native coords not immediately zero',n-len(killed),list(sorted(map(str,killed))),'target',len(F['origin'])-len(F['peels'])-1,flush=True)
    if idx==11 or idx==12:print('radical linear sieve remainder',list(dict.fromkeys(map(str,L))),flush=True)
    R.append(dict(idx=idx,h=h,d=d,groebner=list(map(str,G.exprs)),killed=sorted(map(str,killed)),generators=[dict(poly=str(p),minor=V)for p,V in E.items()]))
 with Path('FMM-A1437-physical-larger-residual-rankone-locus-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
