"""Pure exact audit of two downloaded public data encodings; do not execute notebook or Maple."""
from pathlib import Path
import ast, bz2, hashlib, itertools, json, re
from fractions import Fraction
N=Path('D107-AlphaEvolve-public-verification-rank.ipynb')
L=Path('D107-Lille-public-2x4x5-r32.mpl.bz2')
cells=json.loads(N.read_bytes())['cells']
cell=next(''.join(x['source']) for x in cells if ''.join(x['source']).strip().startswith('#@title Data\n\ndecomposition_245 ='))
node=ast.parse(cell).body[0]
assert isinstance(node,ast.Assign) and [x.id for x in node.targets]==['decomposition_245']
def rational_values(node):
    if isinstance(node,ast.List):
        return [rational_values(x) for x in node.elts]
    neg=isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub)
    if neg:
        node=node.operand
    assert isinstance(node,ast.Constant)
    assert type(node.value) in (float,int)
    x=Fraction(ast.get_source_segment(cell,node))
    return -x if neg else x
F=[]
assert isinstance(node.value,ast.Tuple)
for call in node.value.elts:
    assert isinstance(call,ast.Call) and isinstance(call.func,ast.Attribute)
    assert call.func.value.id=='np' and call.func.attr=='array' and len(call.args)==1 and len(call.keywords)==1 and call.keywords[0].arg=='dtype'
    F.append(rational_values(call.args[0]))
assert [len(f) for f in F]==[8,20,10]
assert all(len(row)==32 for f in F for row in f)
scheme=[[[f[i][k] for i in range(len(f))] for f in F] for k in range(32)]
def check(shape,scheme):
    a,b,c=shape; du,dv,dw=a*b,b*c,c*a
    assert all([len(u),len(v),len(w)]==[du,dv,dw] and all(map(any,(u,v,w))) for u,v,w in scheme)
    scaled=[[[int(2*x) for x in leg] for leg in triple] for triple in scheme]
    assert all(2*x==y for T,S in zip(scheme,scaled) for t,s in zip(T,S) for x,y in zip(t,s))
    target={(i*b+j,j*c+k,k*a+i) for i in range(a) for j in range(b) for k in range(c)}
    observed={}
    for i,j,k in itertools.product(range(du),range(dv),range(dw)):
        got=sum(u[i]*v[j]*w[k] for u,v,w in scaled)
        assert got==(8 if (i,j,k) in target else 0),(i,j,k,got)
        if got: observed[i,j,k]=got
    assert len(observed)==a*b*c
    return {'shape':shape,'active_products':len(scheme),'coefficient_checks':du*dv*dw,'errors':0,'value_palette':sorted({str(x) for t in scheme for leg in t for x in leg})}
def trans(v,m,n):
    return [v[i*n+j] for j in range(n) for i in range(m)]
r=[check((2,4,5),scheme),check((4,2,5),[(trans(u,2,4),trans(w,5,2),trans(v,4,5)) for u,v,w in scheme])]
line=next(x for x in bz2.decompress(L.read_bytes()).decode().splitlines() if x.startswith('Tensor:='))
lx=re.findall(r'Matrix\((\d+), (\d+), (\[\[.*?\]\])\)',line)
assert len(lx)==96
lille=[]
for j in range(0,len(lx),3):
    legs=[]
    for (m,n,raw),shape in zip(lx[j:j+3],[(2,4),(4,5),(5,2)]):
        assert (int(m),int(n))==shape
        rows=[x.strip('[]').split(',') for x in raw[1:-1].split('],[')]
        assert len(rows)==int(m) and all(len(row)==int(n) for row in rows)
        legs.append([Fraction(x) for row in rows for x in row])
    lille.append(legs)
r.extend([check((2,4,5),lille),check((4,2,5),[(trans(u,2,4),trans(w,5,2),trans(v,4,5)) for u,v,w in lille])])
for i,e in enumerate(r):e['source']='AlphaEvolve notebook' if i<2 else 'Lille Maple archive'
out={'sources':[{'file':str(x),'sha256':hashlib.sha256(x.read_bytes()).hexdigest()} for x in (N,L)],'checks':r,'same_ordered_factor_terms':scheme==lille,'two_times_every_factor_integral':True}
Path('audit_D107_public_M425_upper32_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
