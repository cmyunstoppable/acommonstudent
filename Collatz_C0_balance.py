"""Python 3.8+, exact integer/rational verification. Run without -O."""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
upper = [1070797740,823189789,1072711379,1069891668,823115710,1072415063,768893955,804320802,997263660,
         1070797630,823189782,980668965,977002051,824544639,1072484861,769006863,804327859,997235570,
         1070797630,823189789,1072711351,1069612478,823097600,1072484861,740153161,802524503,997235432]
lower = [852231504,854550726,1054086889,1095639236,869745309,1133639340,874540881,855945071,1053847342,
         852231352,854550726,1054086851,1095344682,869763716,1114865683,851273316,854490848,1053828619,
         1150348477,849892648,1128616132,1095639236,869745309,1114865183,851198427,854486168,1053847322]
R = 30*3**80-1
def U(x):
    t = 3*x+1
    return t//(t&-t)
assert U(R)%10!=9 and R%30==29
peak = 0
for start in range(29,10**6,30):
    x = start
    for _ in range(1000):
        if x%10!=9: break
        peak = max(peak,x)
        x = U(x)
    else: raise RuntimeError("escape not verified")
assert peak<R
print("small-range maximum",peak)
lo,hi = F(12247448,10**7), F(1224746,10**6)
assert lo**2 < F(3,2) < F(3*10**6,2*10**6-1) < hi**2
assert pow(16,81,243)==1
def values(vec,c):
    v = [F(a,10**9) for a in vec]
    assert len(v)==27 and min(v)>0 and max(v)<F(6,5)
    for i in range(81):
        y=3*i-1 # representative, only used modulo 243
        b=F(0)
        for k in range(81):
            t=2*16**k*y+2
            if t%9==0:
                b += v[(t//9)%27]/4**k
        yield int(i%3!=0)-v[i%27]+c*b/(1-F(1,4**81))
L,H=min(values(lower,lo)),max(values(upper,hi))
print("outward bounds (decimals for display only)",float(L),float(H))
assert L>F(21196,100000) and H<F(25999,100000)
a=30*2**80-1
x=a
for _ in range(80):
    assert x%30==29
    x=U(x)
assert x==R
assert F(a,R)<F(1,10**14)
assert H+F(6,5)*F(1,10**7)<F(26,100)
r=F(816496,10**6)
assert r**2<F(2,3)*F(10**6,10**6+1)
assert 1/sum(r**i for i in range(7))<F(2421,10000)
print("all certificates passed")
