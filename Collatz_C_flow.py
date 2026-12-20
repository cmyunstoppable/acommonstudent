"""Conditional lower bound for odd Collatz orbits confined to 9 mod 10.
Python 3 + NumPy. Run without -O. No floating point is used for the certificate.
"""
import numpy as np
if not __debug__:
    raise RuntimeError("Run Python without -O")
D, K, Q, R = 3**12, 30, 10**8, 10**7

def coefficient(k):
    # floor(Q * (3/(2*16**k))**(31/200)), computed exactly
    a, b = Q**200 * 3**31, (2*16**k)**31
    lo, hi = 0, 2*Q
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**200*b <= a:
            lo = mid
        else:
            hi = mid
    assert lo**200*b <= a < (lo+1)**200*b
    return lo

# A core parent y = -1 + 3*i (mod 9*D).
# Its child z = (2*16**k*y-1)/3 is in the core iff
# 2*16**k*y+2 == 0 (mod 9). The child's index is (z+1)/3 mod D.
def build():
    base = np.arange(D, dtype=np.int64)
    for k in range(K):
        t = 2*pow(16,k,9*D)
        assert (9*D)*(18*D)+2 < 2**63
        j, = [j for j in range(3) if (t*(3*j-1)+2)%9==0]
        u = t*(3*(3*base+j)-1)+2
        assert np.all(u%9==0)
        yield j, (u//9)%D, coefficient(k)

edges = list(build())
def apply(w):
    # Even the sum over all k fits in signed int64.
    assert 0 < int(w.min()) and int(w.max())*K*2*Q < 2**63
    v = np.zeros(3*D,dtype=np.int64)
    for j, idx, c in edges:
        v[j::3] += w[idx]*c
    return v

w = np.full(D, R, dtype=np.int64)
for step in range(36):
    m = apply(w).reshape(3,D).min(axis=0)//Q
    assert 0 < int(m.min()) and int(m.max())*R < 2**63
    w = (m*R)//m.min()

# Verify each fine residue separately against a factor 1.003.
v = apply(w)
margin = v-(Q*1003//1000)*np.tile(w,3)
print("classes checked",len(v),"weights",int(w.min()),int(w.max()))
print("smallest integer margin",int(margin.min()))
assert int(margin.min())>0
print("Verified expansion > 1.003 at exponent 31/200.")
