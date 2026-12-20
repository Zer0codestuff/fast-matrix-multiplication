"""Exact saturated A projective pair-collision loci on the five-chart base."""
from collections import Counter
import json,time,sys
from sympy import symbols,Poly,groebner,sympify,solve_poly_system
from F175_r45_independent_receiver_atlas import p
def run(path,base):
 tt=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/base).read_text());F=K['known_base_pole_factors']
 x,y,w=symbols('x y w');B=1
 for V,e in F:B*=sum(sympify(v)*x**i*y**j for i,j,v in V)
 stats=Counter();out=[]
 for r in J['A_collision_pending']:
    U=[sympify(w0.replace('^','**'),locals={'x':x,'y':y})for w0 in r['equations']]
    if not U: 
        r['class']='permanent identical';out.append(r);stats[r['class']]+=1;continue
    D=groebner(U+[w*B-1],w,x,y,order='grevlex',domain='QQ',method='f5b')
    if list(D)==[1]:r['class']='exact regular exclusion'
    elif D.is_zero_dimensional:
        E=list(D.fglm('lex'));r['class']='finite exceptional base points';r['lex']=list(map(str,E))
        try:R=solve_poly_system(E,w,x,y,strict=False)or []
        except (ValueError,NotImplementedError):R=[]
        r['rational_points']=[[str(a),str(b)]for c,a,b in R if all(v.is_Rational for v in (a,b,c))]
    else:r['class']='nontrivial collision locus';r['saturated_groebner']=list(map(str,D))
    stats[r['class']]+=1;print({k:v for k,v in r.items()if k!='equations'},time.perf_counter()-tt,flush=True)
    out.append(r)
    (p/'F400-ORLY74-FIVE-CHART-A-COLLISIONS-EXACT.json').write_text(json.dumps(dict(source=path,base=base,stats=stats,pairs=out,seconds=time.perf_counter()-tt),separators=(',',':'))+'\n')
 print('complete',stats,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
