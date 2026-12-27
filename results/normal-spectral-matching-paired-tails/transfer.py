"""Global enclosure for the two-line transfer formula, using python-flint 0.9.0."""

from pathlib import Path

from flint import acb, arb, ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def tangent(b, c):
    """Enclose the value and both first partials after a half-angle substitution."""
    def integrate(component):
        def integrand(x, analytic):
            t = 2*x/(1+x*x)
            z = 1-c*t
            v = z*z-b*b
            # The integrator requests a holomorphic enclosure on complex boxes.
            root = v.sqrt(analytic=analytic)
            return 2*(1, b/v, t*z/v)[component]/((1+x*x)*root)

        integral = acb.integral(integrand, 0, 1)
        assert integral.is_finite() and integral.imag.contains(0)
        return integral.real*2/arb.pi()

    return tuple(map(integrate, range(3)))


def main():
    scale = 10**16
    lower = arb("1.03730541764380")
    upper = arb("1.03730541764381")
    b = arb(5925540497628352)/scale
    c = arb(3727654794129231)/scale
    T = tangent(b, c)[0]
    assert b > 0 and c > 0 and b+c < 1 and T > 0
    assert (b+c)**2 + 1/T**2 > lower**2
    print("Transfer witness exceeds 1.03730541764380")

    rows = Path(__file__).with_name("tangents.txt").read_text().splitlines()
    start = 0
    for row in rows:
        stop, bi, ci = map(int, row.split())
        assert start < stop <= scale and min(bi, ci) >= 0 and bi+ci < scale
        b, c = arb(bi)/scale, arb(ci)/scale
        value, gb, gc = tangent(b, c)
        intercept = value-gb*b-gc*c
        for endpoint in (start, stop):
            s = arb(endpoint)/scale
            for slope in (gb, gc):
                line = intercept + slope*s
                assert line > 0 and s*s + 1/line**2 < upper**2
        start = stop
    assert start == scale
    print(len(rows), "tangents cover [0,1]. Transfer supremum below 1.03730541764381")


if __name__ == "__main__":
    ctx.prec = 128
    main()
