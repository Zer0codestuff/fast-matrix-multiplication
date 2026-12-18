#!/usr/bin/env python3
"""Emit a generic C++ header from the independently checked 49-product circuit."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from integer_addition_circuit import basis_maps,check
def gen(Q,prefix,input_names,text):
    names=input_names.copy()
    for i,a,j,b in Q['gates']:
        label=f'{prefix}{len(names)}'
        lhs=names[i] if a==1 else '-'+names[i]
        rhs=(' + ' if b==1 else ' - ')+names[j]
        text.append(f'  const auto {label} = {lhs}{rhs};')
        names.append(label)
    return [('' if a==1 else '-')+names[i] if k is not None else 'Scalar{}' for k in Q['outputs'] for i,a in [k or (0,1)]]
def main(path):
    R=json.loads(path.read_text());Q=R['verified_circuit'];X=R['factors']
    assert len(X)==49
    for v,c in zip(basis_maps(X),Q['maps']):check(v,c)
    doc=['#pragma once','#include <array>','',
         'namespace astra_f {',
         '// 49 products, integer coefficients; row-major input and output.',
         '// Requires only addition, subtraction, and ordered scalar multiplication.',
         'template<class Scalar>',
         'std::array<Scalar,16> multiply_4x4(const std::array<Scalar,16>& a,',
         '                                  const std::array<Scalar,16>& b) {']
    A=gen(Q['maps'][0],'l',[f'a[{i}]' for i in range(16)],doc)
    B=gen(Q['maps'][1],'r',[f'b[{i}]' for i in range(16)],doc)
    P=[]
    for i,(l,r) in enumerate(zip(A,B)):
        p=f'p{i}';doc.append(f'  const auto {p} = ({l}) * ({r});');P.append(p)
    C=gen(Q['maps'][2],'o',P,doc)
    C=[C[4*j+i] for i in range(4) for j in range(4)]
    doc.append('  return {'+', '.join(C)+'};')
    doc.extend(['}','} // namespace astra_f',''])
    D.joinpath('astra_integer_rank49_circuit.hpp').write_text('\n'.join(doc))
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else D/'4x4x4_48_201_integer_rank49_population_best_circuit.json')
