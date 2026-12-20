"""Complete rational dyad/regroup boundaries of F467 transverse locked arcs."""
from F452_orly74_A_locked_exact_endpoints import *
def build(seed):
 J=json.load(open(f'F467-ORLY74-A-LOCKED-TRANSVERSE-seed{seed}.json'))
 qc,T0=get(J['actual_center']);_,TU=get(J['source'])
 U0=[U[2]for U in T0];S=[]
 for k,F in enumerate(J['extras']):
  if not F.get('exact'):continue
  C=[[ [i,str(fmpq(w)*v)]for i,w in enumerate(F['denominator'])if fmpq(w)*v]for U in U0 for v in U]
  S.append(dict(direction={str(k):1},exact=True,denominator=F['denominator'],numerators=F['numerators']+C))
 dst=f'F469-ORLY74-TRANSVERSE-BOUNDARIES-seed{seed}.json';open(dst,'w').write(json.dumps(dict(source=J['source'],arcs=S),separators=(',',':'))+'\n');return dst
if __name__=='__main__':run(build(int(sys.argv[1])))
