from sympy import symbols, expand, factor, Poly, Rational, Matrix
ell, t, nu, B, C, F, G = symbols("ell t nu B C F G")
Cm = Matrix([[-2, 6], [-6, -6]])
Jm = Matrix([[-Rational(1,8), -Rational(1,8)], [Rational(1,8), -Rational(1,24)]])
assert Cm * Jm == Matrix.eye(2)
for sig in (1, -1):
    U, T, v = B*t, sig*ell + C*t, t
    f, g = (nu*ell + F*t, (nu-12*B)*ell + G*t)
    # For L use the same formula after interchanging f,g.
    cubic = Poly(expand(4*U**3-36*U*T**2+3*v*(U**2+3*T**2)-v**3/4+3*f*v*g), ell,t)
    expect = {
        (2,1):3*(nu*(nu-12*B)-12*B+3),
        (1,2):3*(nu*G+(nu-12*B)*F-sig*6*C*(4*B-1)),
        (0,3):3*F*G-(4*B-1)*(9*C**2-(B+Rational(1,2))**2),
    }
    assert set(cubic.monoms()) == set(expect)
    for mon,value in expect.items(): assert expand(cubic.coeff_monomial(mon)-value)==0
    Bsub = (nu**2+3)/(12*(nu+1))
    for phase in (1,-1):
        replacement = {
            F:nu*(sig*C+phase*(B+Rational(1,2))/3),
            G:(nu-12*B)*(sig*C-phase*(B+Rational(1,2))/3),
        }
        for ex in expect.values(): assert factor(ex.subs(replacement).subs(B,Bsub))==0
    assert factor(expect[(1,2)].subs(B,Bsub).subs(nu,0)) == -9*F
    assert factor(expect[(1,2)].subs(B,Bsub).subs(nu,3)) == 9*G
print("C873: exact Fourier inverse, two signs, six coefficient equations, four parameter substitutions and four exceptional checks verified")
