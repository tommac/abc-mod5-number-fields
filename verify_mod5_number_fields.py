"""Selected exact checks for the full level-five family. Python 3.9+."""
from fractions import Fraction as F
from math import gcd

if not __debug__:
    raise RuntimeError("Run without optimization.")


def val(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def model(b):
    return (1-b,-b,-b,-5*b**3-10*b*b+5*b,-b**5-10*b**4+5*b**3-15*b*b+b)


def invariants(a):
    a1,a2,a3,a4,a6 = a
    b2,b4,b6 = a1*a1+4*a2, 2*a4+a1*a3, a3*a3+4*a6
    b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    c4 = b2*b2-24*b4
    c6 = -b2**3+36*b2*b4-216*b6
    disc = -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    return b2,b4,b6,b8,c4,c6,disc


def section(t):
    b = -t**5
    a1,a2,a3,a4,a6 = model(b)
    b2,b4,b6,b8,c4,c6,disc = invariants(model(b))
    x = t**8-t**7+2*t**6+2*t**5+5*t**4+3*t**3+2*t**2+t
    minus,plus = t**4-3*t**3+4*t**2-2*t+1, t**4+2*t**3+4*t**2+3*t+1
    ell = t*minus*plus**2
    assert (t*t+t-1)*minus*plus == t**10+11*t**5-1
    assert (a1*x+a3)**2+4*(x**3+a2*x*x+a4*x+a6)==ell**2
    phi3 = 3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8
    d4 = (2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x
          +(b2*b8-b4*b6)*x+b4*b8-b6**2)
    assert d4*ell**4 == phi3**3


def identities():
    # In b every identity here has degree at most 12. The two pairs
    # of nonzero points of the Tate kernel have x-coordinates 0 and b.
    for b in range(13):
        b2,b4,b6 = invariants((1-b,-b,-b,0,0))[:3]
        total = weighted = 0
        for x in (0,b):
            t = 6*x*x+b2*x+b4
            u = 4*x**3+b2*x*x+2*b4*x+b6
            total += t
            weighted += u+x*t
        assert model(b)[3:]==(-5*total,-b2*total-7*weighted)
        c4,c6,disc = invariants(model(b))[4:]
        assert c4==b**4+228*b**3+494*b*b-228*b+1
        assert disc==b*(b*b-11*b-1)**5
        assert c4-3125*b*b==(b*b-11*b-1)*(b*b+239*b-1)
    # The substituted b_i have degree at most 5i, X degree 8, L degree
    # 13. Thus deg(P3)<=40, deg(D4)<=60, deg(psi5)<=120.
    for t in range(121):
        section(t)
    print("Quotient, invariants, cusp factors and section identities passed by interpolation.")


identities()


class RealFive:
    """Exact arithmetic on a+b*alpha, with alpha^2=1-alpha."""
    def __init__(self, a, b=0):
        self.a,self.b = a,b

    @staticmethod
    def cast(z):
        return z if isinstance(z,RealFive) else RealFive(z)

    def __add__(self,z):
        z = self.cast(z)
        return RealFive(self.a+z.a,self.b+z.b)

    __radd__ = __add__

    def __neg__(self):
        return RealFive(-self.a,-self.b)

    def __sub__(self,z):
        return self+(-z)

    def __rsub__(self,z):
        return z+(-self)

    def __mul__(self,z):
        z = self.cast(z)
        return RealFive(self.a*z.a+self.b*z.b,self.b*z.a+(self.a-self.b)*z.b)

    __rmul__ = __mul__

    def __pow__(self,n):
        assert n>=0
        z = RealFive(1)
        for _ in range(n):
            z *= self
        return z

    def __eq__(self,z):
        w = self-z
        return w.a==w.b==0

    def w(self):
        # The unique prime above five has residue degree one and
        # ramification index two. Normalize to w(5)=1.
        return F(val(self.a*self.a-self.a*self.b-self.b*self.b,5),2)


alpha = RealFive(0,1)
beta = -1-alpha
b0,b1 = -alpha**5,-beta**5
assert b0+b1==11 and b0*b1==-1 and (b0-b1).w()==F(3,2)
for a in [alpha,beta]:
    b = -a**5
    c4,c6,disc = invariants(model(b))[4:]
    assert disc==0 and c6==5**6*b*b*(11*b+2)
    assert 11*b+2==(3+a)*(2*a+1)**2*a**6
    assert a*a-4==-(3+a)
    cs = [c4,4*b**3+684*b*b+988*b-228,6*b*b+684*b+494,4*b+228,RealFive(1)]
    assert [2*c.w() for c in cs]==[10,9,6,3,0]
# The actual t=6*alpha tests the open interval 3/2 < x < 5/2.
b = -(6*alpha)**5
c4,c6,disc = invariants(model(b))[4:]
assert (b-b0).w()==2 and (b-b1).w()==F(3,2)
assert c4.w()==5 and disc.w()==F(35,2) and 3*c4.w()-disc.w()==F(-5,2)
# At z=1+pi, pi^8-5pi^6+10pi^4-10pi^2+5=0, the unique
# minimum in the binomial expansion gives v(b-b0)=5.
degrees = [8*val(c,5)+i for i,c in enumerate([5,10,10,5,1],1)]
assert degrees.count(min(degrees))==1 and min(degrees)==5
v4,vdisc = 4*min(degrees),10*min(degrees)
assert (v4,vdisc,3*v4-vdisc)==(20,50,10)
assert 12//gcd(12,vdisc)==6 and 6*vdisc==300
print("Cusp separation, tangent identities, coefficient valuations and two 5-adic examples passed.")


lam, inv = -2-alpha, -2-beta
assert lam*alpha==beta and lam*inv==1 and lam**5+inv**5==-123
assert -(lam**5-1)**2==125*lam**5
scale = F(125**125,4**4*121**121)
y = F(4,125)
assert scale*y**4*(1-y)**121==1
# Differentiate q using numerator and denominator, then clear
# denominators. Degree at most 14, enough evaluation points.
for s in range(15):
    u,v = -(s**5-1)**2,125*s**5
    du,dv = -10*s**4*(s**5-1),625*s**4
    assert du*v-u*dv == -625*s**4*(s**10-1)
# P' after removing its common constant and y^3(1-y)^120.
for y in [0,1]:
    assert 4*(1-y)-121*y==4-125*y
assert 10*125+2-12==1240
for d in range(1,129):
    m = 12
    for p in [2,3]:
        power = p
        while power<=4*d:
            m *= p
            power *= p
    assert 4*m<=768*d*d
    assert all((m//gcd(m,e))%12==0 for e in range(1,4*d+1))
print("Conjugate cusps, Belyi critical values and tame-index checks through d=128 passed.")
