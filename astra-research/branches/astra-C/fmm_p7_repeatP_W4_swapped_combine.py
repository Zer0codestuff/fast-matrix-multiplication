"""Combine independently derived external Q-span and common-line constraints for both swapped."""
from pathlib import Path
import sympy as s,json
u,v,l,w,t=s.symbols('u v l w t');mm,n=s.symbols('m n')
A=json.loads(Path('C-FMM-601-repeatP-W4-both-swapped-Qrank.json').read_text())
B=json.loads(Path('C-FMM-621-repeatP-W4-both-swapped-observation.json').read_text())
O={}
for k0,a in A.items():
 if k0 not in B:continue
 # C601 names the three relative right scales (l,m,n); C621 uses (u,v,l).
 es=[s.sympify(e).subs({l:u,mm:v,n:l},simultaneous=True) for e in a['equations']]
 old=s.groebner(list(map(s.sympify,B[k0]['basis'])),t,u,v,l,w,domain='QQ',order='grevlex')
 es2=list(dict.fromkeys(old.reduce(z)[1] for z in es));es2=[z for z in es2 if z]
 G=s.groebner(list(old)+es2,t,u,v,l,w,domain='QQ',order='grevlex')
 print(k0,'new',len(es2),'basis',list(G),flush=True);O[k0]={'additional_equations':list(map(str,es2)),'basis':list(map(str,G))};Path('C-FMM-624-repeatP-W4-swapped-combined.json').write_text(json.dumps(O,indent=2))
