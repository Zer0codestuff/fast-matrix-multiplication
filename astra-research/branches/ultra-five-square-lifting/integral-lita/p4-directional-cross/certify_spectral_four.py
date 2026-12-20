#!/usr/bin/env python3
"""Directed exact spectral certificate including the four-box atlas."""
from fractions import Fraction as Q
import hashlib,json
from pathlib import Path
import certify_type_spectral as core
P=Path(__file__).with_name('k4-spectral-boxes.json')
atlas=json.loads(P.read_bytes())
parent=core.funcs
def funcs(e):
    A,a=parent(e)
    t=e/3;alpha=(e-1)/2;beta=e-2
    H=((t,)*3,(beta,1,1),(alpha,1,alpha),(alpha,alpha,1))
    for k in (0,2):
        X=atlas[k]['boxes'];T=(0,)*4
        A[0].append(core.optlog(H,core.cert_boxes(T,X),4))
        Y=[tuple(tuple(15-j for j in V[i])for i in (0,2,1))for V in X]
        A[0].append(core.optlog(H,core.cert_boxes(T,Y),4))
    return A,[a,hashlib.sha256(P.read_bytes()).hexdigest()]
core.funcs=funcs
if __name__=="__main__":
    for q in [(30,11874,209,'2.7550735'),(30,11877,210,'2.7551331'),(32,14183,240,'2.75517095')]:
        print(json.dumps(core.certificate(*q),sort_keys=True),flush=True)
