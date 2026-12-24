"""Exact rational checks, Dec 14 manuscript pp. 7–8, 31–34. Run without -O."""
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("assertions required")

def log_bounds(x):
    # log x = 2 atanh(t); bound the positive tail by a geometric series.
    t = (Q(x)-1)/(Q(x)+1)
    assert 0 <= t < 1
    lo = sum(2*t**i/i for i in range(1,81,2))
    return lo, lo+2*t**81/(81*(1-t*t))

L,U = log_bounds(2)
l3,u3 = log_bounds(3)
g = Q('.10729')
delta = g-Q(1,12)
assert Q('1.73205')**2 < 3 < Q('1.732051')**2
for x,y,r in [('3.732051','1.55114','2.50061'),('.26795','.64470','1.98681')]:
    x,y,r = map(Q,(x,y,r))
    assert y**3>x and r*r>y and r**3-3*y*r>4
assert log_bounds(Q('2.50061')*Q('1.98681'))[1]/4 < Q('.4008')
def cx(a,b):
    return (Q(1,4)+a)*u3-Q('.31891')+b*U
assert cx(Q(7,18),Q(1,6)) < Q('.49851')
assert cx(Q(5,36),Q(7,24)) < Q('.31050')
assert cx(Q(5,36),Q(1,6)) < Q('.224')
assert (Q(7,24)+Q(1,6)-3*g)*L > Q('.0945')
assert (Q(1,4)+Q(7,78))*u3-Q('.256040')-Q('.306')*L < -Q('.0948')
assert Q('.89931')/delta < Q('37.54') < 55*L
assert Q('75.08') < 39*log_bounds(7)[0]
for a,y,r,c in [('1/6','.303','1.74','.277'),('.455','.5916','1.855','.309'),('.5','.63','1.87','.313')]:
    a,y,r,c=map(Q,(a,y,r,c))
    assert y**3>a*a and r**3>3*y*r+4-2*a and log_bounds(r)[1]/2<c
r=Q('2.087')
assert (r**3-3*r)>0 and (r**3-3*r)**2>8 and log_bounds(r)[1]/2<Q('.368')
assert (6*U+log_bounds(Q(5,4))[1])/12<Q('.3652')
assert (Q('.2182')+Q('.05112')*U)/(Q('.17311')-Q(1,6)) < 57*L
assert (Q('.592')+Q('.10009')*U)/(Q('.10009')-Q(1,12)) < 57*L
print('Height arithmetic passed, conditional on the input inequalities.')
# Lemma 2.4: |T| < 2 sqrt(3) 2^(55/7), then 3^j |T| a seventh power.
assert 12**7*2**110 < 804**14 and 7**6 > 804
assert [(j,t) for j in (0,1) for t in range(1,804)
        if (j==0 or t%3==0) and 3**j*t in (1,128,2187)] == [(0,1),(0,128),(1,729)]
assert 4**7 > 3*803 and 2**11 > 803 and 3**10 > 803
for T,m in [(1,252),(128,126)]:
    assert [t for t in range(-252,253) if t%m==1 and abs(t)**7*T<2**55]==[1]
assert 108**14*729**2 > 3*2**110
ts=[t for t in range(-107,108) if t%2 and t%7==1 and t%9==7]
assert ts==[-83,43]
for a in range(13):
    v=(a*a+3*243**2)*10%13
    assert (a**6-5*a**4*v+6*a*a*v*v-v**3)%13 not in {pow(t,7,13) for t in ts}
print('Trace candidate and residue exclusions passed.')

# Refinement of §7.3 for the pair 4-full outside 3.
# On D use the actual endpoint root test from 7.2 and the minimum saving.
assert Q(4,13) > Q('.3065')
D = (log_bounds(Q('1.87'))[1]/2 + (Q(1,4)+Q(7,78))*u3
     - Q('.256040') - (Q('.3065')-Q('.05112'))*L)/(Q('.17311')-Q(1,6))
# On X the largest term has no log penalty. Otherwise apply the sharper
# nonlargest bound, retaining the unrounded alternative C_X in Lemma 7.1.
C = cx(Q(5,36),Q(1,6))
X = (max(Q('.368'),Q('.3652')+Q('.10009')*U)+C)/(Q('.10009')-Q(1,12))
assert D < Q('39.291') and X < Q('39.294') < Q('56.69')*L
print('Conditional refined log bounds D, X:',float(D),float(X))
