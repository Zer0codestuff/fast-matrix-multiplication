"""Generate one-defect odd chart with gamma_C literally zero, keeping the other phase gauges."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
src=E/'E35_odd_successive_defect_completions.py';S=src.read_text()
a="        allow_gamma(U);views=tuple(U._View(ctx,(2,3),False) for _ in range(3))"
b="""        allow_gamma(U);views=tuple(U._View(ctx,(2,3),False) for _ in range(3))
        v=views[2];shift=v.gamma;v.gamma=U._Form()
        v.a=[x-shift for x in v.a];v.b=[x+shift for x in v.b];v._entries={}
        v.row_sums={b:tuple(U._sum(ctx.weight(k)*v.entry(b,i,k) for k in range(d+1)) for i in range(d+1)) for b in (0,3)}
        v.column_sums={b:tuple(U._sum(ctx.weight(k)*v.entry(b,k,i) for k in range(d+1)) for i in range(d+1)) for b in (0,3)}"""
assert a in S
S=S.replace(a,b).replace('_Q_odd_LITA_successive_defect_fill.txt.gz','_Q_B-E35-C-gamma0-raw.txt.gz').replace("f'E35-odd-successive-defect-completion-n","f'B-E35-C-gamma0-source-n")
ns={'__name__':'B_gamma0_odd','__file__':str(src)}
exec(compile(S,str(src),'exec'),ns);ns['HERE']=HERE
if __name__=='__main__':ns['run'](int(sys.argv[1]),(0,),False,True,True)
