"""Close a minor-ideal zero locus by exact affine case splits and constant pivots."""
from pathlib import Path
import itertools as it,json,sys
import sympy as sp
from fmm_a1343_projector_multientry_unit_combinations import reduce

def go(M,x,eq,n,trace,count):
 count[0]+=1
 if count[0]>80:return dict(status='budget',trace=trace),False
 E=set(z for v in eq if (z:=sp.expand(v)))
 if any(z.is_Rational for z in E):return dict(status='nonzero equation',trace=trace),True
 lin=[]
 for z in E:
    ff=[p for p,k in sp.factor_list(z,*x)[1]]
    if ff and all(sp.Poly(p,*x).total_degree()==1 for p in ff):lin.append(ff)
 if lin:
    L=min(lin,key=lambda u:(len(u),sum(len(p.free_symbols)for p in u),sorted(map(str,u))))
    R=[];ok=True
    for p in L:
        w=max(p.free_symbols,key=str);e=sp.solve(p,w)[0];sub={w:e}
        V=M.subs(sub,simultaneous=True).applyfunc(sp.expand)
        U=[v for v in x if v!=w]
        print('branch',len(trace),p,flush=True)
        Q,yes=go(V,U,[v.subs(sub,simultaneous=True)for v in E],n,trace+[[str(w),str(e)]],count)
        R.append(Q);ok&=yes
    return dict(status='split',trace=trace,polynomial=str(sp.prod(L)),children=R),ok
 p,V,I,J=reduce(M,x,n)
 N=sum(z[0]=='pivot'for z in p)
 print('leaf',trace,'need',n,'pivots',N,'eq',len(E),flush=True)
 if N>=n:return dict(status='units',trace=trace,operations=p),True
 if E:
    G=sp.groebner(E,*x,domain=sp.QQ,order='grevlex')
    if G.exprs==[1]:return dict(status='groebner',trace=trace),True
    if set(G.exprs)!=E and any(all(sp.Poly(p,*x).total_degree()==1 for p,k in sp.factor_list(z,*x)[1])for z in G.exprs):
        Q,yes=go(M,x,G.exprs,n,trace,count)
        return dict(status='new basis',trace=trace,basis=list(map(str,G.exprs)),child=Q),yes
 return dict(status='open',trace=trace,pivots=N,equations=list(map(str,E))),False

def main():
 h,a,b=map(int,sys.argv[1:])
 t=f'{h}{a}{b}'
 D=json.loads(Path('FMM-A1345-normalized-chart-stabilizer-elimination-result.json').read_text())
 R=next(r for r in D if (r['h'],*r['ab'])==(h,a,b))
 p=json.loads(Path(f'FMM-A1346-normalized-chart-selected-minor-ideal-{t}.json').read_text())
 x=sp.symbols(' '.join(R['x'])); M=sp.zeros(*R['size'])
 for i,j,z in R['residual']:M[i,j]=sp.sympify(z)
 n=46-R['pivots'];E=list(map(sp.sympify,p['ideal']))
 C=[0];W,yes=go(M,x,E,n,[],C)
 print(t,'verified',yes,'nodes',C,flush=True)
 with Path(f'FMM-A1356-normalized-chart-affine-cover-result-{t}.json').open('x')as file:json.dump(dict(h=h,ab=[a,b],certificate=W,closed=yes),file,indent=2)
if __name__=='__main__':main()
