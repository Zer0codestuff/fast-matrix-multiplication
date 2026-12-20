#!/usr/bin/env python3
"""Independent exact replay for the integral two-row matrix-vector certificate."""
import importlib.util
import json
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
ref = importlib.util.spec_from_file_location('signed_cube_replay',
                                             HERE.parent/'universal-dot'/'verify.py')
cube = importlib.util.module_from_spec(ref)
ref.loader.exec_module(cube)


def make_eval(h, degree):
    ids = [g for g in range(1 << h) if g.bit_count() <= degree]
    values = [[int((g & s) == s) for s in ids] for g in range(1 << h)]
    return values, ids


def tri_check(L, ids):
    for i, g in enumerate(ids):
        assert L[g][i] == 1
        assert not any(L[g][i+1:])


def replay_certificate(c):
    h,d,t,m = (c[key] for key in ('h','d','t','m'))
    L, left_ids = make_eval(h,h-d-t-1)
    V, right_ids = make_eval(h,d)
    tri_check(L,left_ids)
    tri_check(V,right_ids)
    a,b,N = len(L[0]),len(V[0]),1<<h
    assert a>m*b
    W = c['masks']
    R = c['right_inverse']
    assert len(W) == m and all(len(w)==N for w in W)
    assert len(R) == a and all(len(r) == m*b for r in R)
    P = [[sum(x*y for x,y in zip(L[g],col)) for col in zip(*R)] for g in range(N)]
    qids = [g for g in range(N) if g.bit_count() <= t]
    assert sum(x['determinant']*x['multiplier'] for x in c['minor_witness']) == 1
    # Confirm the complete coefficient equations independently of the
    # construction's OR-index shortcut or any supplied determinant.
    count = 0
    for j in range(m):
        for s in range(m*b):
            for r in range(b):
                assert sum(W[j][g]*P[g][s]*V[g][r] for g in range(N)) == (s == j*b+r)
                count += 1
    for Q in qids:
        check = [g for g in range(N) if g&Q == Q]
        for s in range(a):
            for r in range(b):
                assert sum(cube.sign(g)*L[g][s]*V[g][r] for g in check) == 0
                count += 1
    ns = 0
    erase = (N-1,)
    rng = Random(213)
    for mod in (0,2,6):
        Ring = cube.Ring(mod)
        def rnd():
            return Ring.reduce(rng.randint(-5,5) for _ in range(4))
        X,Y = [rnd() for _ in range(m*b)],[rnd() for _ in range(b)]
        expected = [Ring.total(Ring.mul(X[j*b+r],Y[r]) for r in range(b))
                    for j in range(m)]
        assert any(Ring.mul(X[j],Y[j]) != Ring.mul(Y[j],X[j]) for j in range(b))
        p = [Ring.total(Ring.integral(w,x) for w,x in zip(row,X)) for row in P]
        q = [Ring.total(Ring.integral(w,x) for w,x in zip(row,Y)) for row in V]
        result = {g:Ring.mul(p[g],q[g]) for g in range(N)}
        visible = {g:val for g,val in result.items() if g not in erase}
        for target in (-1,*visible):
            y = visible.copy()
            if target != -1:
                error = Ring.reduce((1,-1,0,1))
                y[target] = Ring.add(y[target],error)
            dec = cube.decode(y,range(N),qids,erase,1,Ring)
            assert result == dec
            assert expected == [Ring.total(Ring.integral(W[j][g],dec[g]) for g in range(N))
                                for j in range(m)]
            ns += 1
    return (m,b,N-len(erase),count,ns)


if __name__ == '__main__':
    c = json.loads((HERE/'matvec-2x29.json').read_text())
    m,b,N,cnt,ns = replay_certificate(c)
    print(f'{m}x{b} by {b}x1, {N} actual product queries')
    print(f'{cnt} exact coefficient identities; {ns} noncommuting physical replays')
    print('All live locations and a clean run over each of M2(Z), M2(F2), M2(Z/6).')
