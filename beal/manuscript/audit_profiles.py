"""Upper certificates for (4.4) directly from [31] (2.2)-(2.4)."""
from fractions import Fraction as Q
from itertools import product, combinations
if not __debug__:
    raise RuntimeError("assertions required")

def log(t,upper):
    z=(t-1)/(t+1)
    partial=2*sum(z**i/i for i in range(1,80,2))
    return partial+(2*abs(z)**81/(81*(1-z*z)) if upper else 0) if z>=0 else -log(1/t,not upper)

# Convex trapezoid bound for 1/x on [n,N] gives gamma >= H_n-log n-1/(2n).
# Machin identity with alternating truncations below pi.
def atan(q,n):
    return sum(Q((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))
pi_lower=16*atan(5,8)-4*atan(239,3)
n=1024
gamma_lower=sum(Q(1,i) for i in range(1,n+1))-10*log(Q(2),True)-Q(1,2*n)
constant=gamma_lower+log(2*pi_lower,False)

def F(t,sign):
    return sign*t*log(t,sign>0) if t else Q(0)

for name,slots,bound in [('D',[(1,2,2),(2,5,1)],'-.256040'),('X',[(1,4,2)],'-.31891')]:
    intervals=[(Q(1,b),Q(1,a),k) for a,b,k in reversed(slots)]
    R=sum(k*(h-l) for l,h,k in intervals)
    total=Q(0)
    for p in [2,3]:
        q=p
        contact=Q(0)
        while q<slots[-1][1]:
            for (a,b,k),(c,d,j) in product(slots,repeat=2):
                contact+=k*j*max(Q(0),Q(1,max(a,q*c))-Q(1,min(b,q*d)))
            q*=p
        print(name,p,contact)
        total+=contact*log(Q(p),True)
    # Direct one-column bound: D0 includes the full scalar contact.
    B_lower=sum(k*log(Q(b,a),False) for a,b,k in slots)
    unstable=total/R-B_lower/2
    print(name,'unstable upper',float(unstable))
    assert unstable<Q(bound)
    for l,h,k in intervals:
        total+=Q(k*k,2)*(F(h,1)+F(l,-1)+F(h-l,-1)-(h-l)*constant)
    for (l,h,k),(a,b,j) in combinations(intervals,2):
        total+=Q(k*j,2)*(F(b-l,-1)+F(a-l,1)+F(b-h,1)+F(a-h,-1))
    for (l,h,k),(a,b,j) in product(intervals,repeat=2):
        total+=Q(k*j,4)*(F(h+b,1)+F(h+a,-1)+F(l+b,-1)+F(l+a,1))
    print(name,'R',R,'Phi upper',float(total/(2*R)))
    assert total/(2*R)<Q(bound)
