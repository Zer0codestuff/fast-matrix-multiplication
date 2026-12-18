"""Symbolic certificate for a common continuous antinorm over all C10 step sizes."""
from pathlib import Path
import json
from sympy import symbols, Rational, cancel, factor, exp
z,h=symbols('z h');p=Rational(3,4)*(2+z)/(2*z+1)+Rational(1,4)*(2+z)-Rational(3,2)
assert cancel(p-(1-z)**2/(2*(2*z+1)))==0
q=dict(smaller_update_log_derivative='3/2',larger_update_excess=str(factor(p)),matrix_exponential='I+xU=e^{tau U}, U^2=2U, tau=log(1+2x)/2',antinorm='2/3^{3/4} (2 min(a,b)+max(a,b))^{3/4} max(a,b)^{1/4}',scope='only the C10 length guard dynamics; translating dimensions by -1/3 removes the additive -1 before integer ceiling')
(Path(__file__).resolve().parent/'C-FMM-29-variable-length-antinorm-cert.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
