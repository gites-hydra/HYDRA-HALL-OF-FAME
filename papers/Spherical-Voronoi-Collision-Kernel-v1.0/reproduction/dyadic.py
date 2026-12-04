# Exact dyadic outward interval arithmetic. No floating-point computation of endpoints.
from fractions import Fraction as F
from math import isqrt
P=128
S=1<<P
def precision(p):
 global P,S
 P=p;S=1<<p
def require(b,msg):
 if not b: raise ValueError(msg)
def ceildiv(a,b):return -((-a)//b)
class I:
 __slots__=('l','h')
 def __init__(self,x=0):
  if isinstance(x,I):self.l,self.h=x.l,x.h
  else:
   f=F(x)*S;self.l=f.numerator//f.denominator;self.h=ceildiv(f.numerator,f.denominator)
 @classmethod
 def raw(cls,l,h):
  require(l<=h,'ordered endpoints');o=object.__new__(cls);o.l=l;o.h=h;return o
 def __add__(a,b):
  b=I(b);return I.raw(a.l+b.l,a.h+b.h)
 __radd__=__add__
 def __neg__(a):return I.raw(-a.h,-a.l)
 def __sub__(a,b):return a+-I(b)
 def __rsub__(a,b):return I(b)+-a
 def __mul__(a,b):
  b=I(b);v=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I.raw(min(v)//S,ceildiv(max(v),S))
 __rmul__=__mul__
 def inv(a):
  require(a.l*a.h>0,'zero denominator');return I.raw(S*S//a.h,ceildiv(S*S,a.l))
 def __truediv__(a,b):return a*I(b).inv()
 def __rtruediv__(a,b):return I(b)*a.inv()
 def sqrt(a):
  require(a.l>=0,'sqrt domain');l=isqrt(a.l*S);h=isqrt(a.h*S);return I.raw(l,h+(h*h<a.h*S))
 def sq(a):
  v=[a.l*a.l,a.h*a.h];return I.raw((0 if a.l<=0<=a.h else min(v))//S,ceildiv(max(v),S))
 def __pow__(a,n):
  require(type(n)==int and n>=0,'power');z=I(1)
  while n:
   if n&1:z=z*a
   a=a.sq();n//=2
  return z
 def width(a):return F(a.h-a.l,S)
 def endpoints(a):return [str(F(a.l,S)),str(F(a.h,S))]
 def absmax(a):return F(max(abs(a.l),abs(a.h)),S)
 def contains(a,x=0):return F(a.l,S)<=F(x)<=F(a.h,S)
 def positive(a):return a.l>0
 def intersects(a,b):return max(a.l,b.l)<=min(a.h,b.h)
 def inflate(a,b):
  b=I(b);require(b.l>=0,'inflation');return I.raw(a.l-b.h,a.h+b.h)
def atan_point(k):
 if k<0:return -atan_point(-k)
 require(k*2<=S,'atan range <=1/2')
 x=I.raw(k,k);x2=x.sq();term=x;z=I(0)
 # alternating series, P+8 terms; explicit next term bound; exact monotonicity.
 for n in range(P+8):
  z=z+((-1 if n%2 else 1)*term)/(2*n+1);term=term*x2
 return z.inflate(term/(2*(P+8)+1))
def atan(x):
 x=I(x);return I.raw(atan_point(x.l).l,atan_point(x.h).h)
def pi():return 16*atan(I(F(1,5)))-4*atan(I(F(1,239)))
def acos(d):
 d=I(d);require(d.l>-S and d.h<S,'acos domain')
 return 2*atan(((1-d)/(1+d)).sqrt())
def vecadd(a,b):return tuple(x+y for x,y in zip(a,b))
def vecsub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(a,b):return tuple(x*b for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def norm(a):return sum(x.sq() for x in a).sqrt()
def unit(a):return scale(a,1/norm(a))
def enc(x):
 if isinstance(x,I):return x.endpoints()
 if isinstance(x,(tuple,list)):return [enc(y) for y in x]
 if isinstance(x,dict):return {k:enc(y) for k,y in x.items()}
 return x
def selftest():
 # exhaustive elementary endpoint properties at small grid, exact rational comparisons.
 precision(8);n=0
 for a in range(-7,8):
  for b in range(a,8):
   x=I.raw(a,b)
   for c in range(-7,8):
    y=I.raw(c,c+2)
    for v in [F(a,S),F(b,S)]:
     for w in [F(c,S),F(c+2,S)]:
      require((x+y).contains(v+w) and (x*y).contains(v*w),'elementary test')
      if c*(c+2)>0:require((x/y).contains(v/w),'div test')
      n+=1
   if a>=0:
    z=x.sqrt();require(z.l*z.l<=a*S and z.h*z.h>=b*S,'sqrt test')
 precision(128)
 require(pi().l> I(F(314159,100000)).h and pi().h<I(F(314160,100000)).l,'pi bracket')
 require(atan(I(0)).contains(0),'atan zero')
 require(acos(I(F(4,5))).positive(),'acos positivity')
 return n
