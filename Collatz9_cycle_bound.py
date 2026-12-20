"""Python 3.9+. Conditional on all odd cycle points being >= M.
No search certificate for M is included. No floating point used for comparisons.
"""
from fractions import Fraction as F
from collections import defaultdict
if not __debug__:
    raise RuntimeError("Run without -O")
M = 30 * 2**84
H = F(0)
fudge = F(1000001, 1000000)
assert (1 + F(1,3*M))**168 < fudge
for j in range(80):
    h = 85+j
    # dp[s][t]: prefixes with s shortcut steps and t odd steps.
    # Stop at the first complete token reaching or crossing h.
    dp = [defaultdict(int) for _ in range(h+4)]
    dp[1][1] = 1
    for s in range(1,h):
        for t,c in dp[s].items():
            for a,b in [(1,1),(4,0)]:
                if 2**(s+a)*1000000 < 3**(t+b)*2**(j+1)*1000001:
                    dp[s+a][t+b] += c
    H += F(sum(sum(row.values()) for row in dp[h:]), M<<j)
base = F(7,5)
assert base**(-1) + base**(-4) < 1
tail = base**(165+3)/(M<<80)/(1-base/2)
assert H+tail < F(101,10**19)
def logbounds(x):
    a = F(x-1,x+1)
    lower = sum(2*a**(2*j+1)/(2*j+1) for j in range(90))
    return lower,lower+2*a**181/(181*(1-a*a))
u,v = logbounds(2)
w,z = logbounds(3)
lo,hi = (w/v-1)/4,(z/u-1)/4
A = 146240625180289045363434735986954127189953
assert A < 10**42*lo < 10**42*hi < A+1
assert F(122,10**20)*10**42 == 1220000000000000000000000
assert (H+tail)/(12*u) < F(122,10**20)
p,q = 116278948077638991,795120698740773566
r,s = 19987654332324892,136676483074956903
assert p*s-r*q == 1 and 0<s<q
assert p-q*hi>0 and r-s*lo<0 and p-r-(q-s)*hi>F(134,10**20)
assert p-q*lo<F(11,10**20)
# If 0<n<q and K-n*theta>0, (K,n)=a*(p,q)+b*(r,s)
# has a=K*s-n*r>=1 and b<=-1. Hence error >= (p-r)-(q-s)*theta.
print("Assumed minimum:", M)
print("Reciprocal sum upper bound (rounded):",float(H+tail))
print("Log correction upper bound (rounded):",float((H+tail)/(12*u)))
print("Conditional minimum odd period:",q)
print("Conditional minimum rising steps:",q-p)
