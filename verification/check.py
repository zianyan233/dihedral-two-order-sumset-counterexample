"""Exact finite replay for the dihedral arithmetic (not a proof by sampling)."""
from fractions import Fraction

def mul(g, h):
    x, s = g
    y, t = h
    return (x + s*y, s*t)

def in_a(h):
    return h[1] == -1 and h[0] >= 1

count, bound, product = 0, 0, 0
for n in range(1, 18):
    f = {(t,s) for t in range(-n,n+1) for s in [-1,1]}
    assert Fraction(sum(map(in_a,f)),len(f)) == Fraction(n,4*n+2)
    for a in range(-34,35):
        for s in [-1,1]:
            g = a,s
            for t in ({mul(g,h) for h in f}, {mul(h,g) for h in f}):
                assert len(t&f) == 2*max(0,2*n+1-abs(a))
                assert len(t^f) == 4*min(2*n+1,abs(a))
                count += 1
for x in range(-64,65):
    for y in range(-32,33):
        b, c = (x,1), (y,-1)
        assert (in_a(mul(b,c)) and in_a(mul(c,b))) == (1-y <= x <= y-1)
        bound += 1
    if x >= 0:
        for y in range(1,33):
            assert in_a(mul((x,1),(y,-1)))
            product += 1
print(f"PASS: {count} translations, {bound} two-order cases, {product} one-order cases")
