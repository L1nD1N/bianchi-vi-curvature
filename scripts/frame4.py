"""Independent four-dimensional calculation using the full frame connection."""
from certificate import x,z,r,b,n,a,F,v,w,d
from sympy import symbols, expand, MutableDenseNDimArray,reduced, factor
from itertools import product
s=symbols('s')
I=range(4)
g=[-1,1,1,1]
def frame(k,x,z,r,b,n,a):
 C=MutableDenseNDimArray.zeros(4,4,4)
 C[0,1,1]=-k-x
 C[0,2,1]=2*s*b
 C[0,2,2]=-k+x+z
 C[0,3,2]=2*s*r
 C[0,3,3]=-k-z
 C[2,3,1]=2*s*n
 C[2,3,2]=a
 C[3,1,1]=2*a
 for i,j,h in product(I,repeat=3):
  if C[i,j,h]!=0:C[j,i,h]=-C[i,j,h]
 Y=MutableDenseNDimArray.zeros(4,4,4)
 for i,j,h in product(I,repeat=3):
  Y[i,j,h]=(C[i,j,h]-g[i]*g[h]*C[j,h,i]+g[j]*g[h]*C[h,i,j])/2
 return C,Y
S=n*n+a*a
vel=(2*S*x-6*b*b+8*n*n,2*S*z+6*r*r-4*n*n-3*a*a,(2*S-x-2*z)*r,(2*S+2*x+z)*b-4*n*a,-2*(1-S+x)*n+3*b*a,(-2+2*S+z)*a)
T=x*x+x*z+z*z+3*(r*r+b*b+n*n+a*a)-3
J=2*b*n+x*a
C,Y=frame(1,x,z,r,b,n,a)
C1,Y1=frame(0,*vel)
def DY(i,j,l,k):return -(3-2*S)*Y[j,l,k]-Y1[j,l,k] if i==0 else 0
def R(i,j,k,l):
 return expand(g[k]*(DY(i,j,l,k)-DY(j,i,l,k)+sum(Y[j,l,h]*Y[i,h,k]-Y[i,l,h]*Y[j,h,k]-C[i,j,h]*Y[h,l,k] for h in I)))
def red(f):return reduced(f,[s*s-3],s,r,b,n,a,x,z)[1]
rs={p:R(*p) for p in product(I,repeat=4)}
norm=expand(sum(g[i]*g[j]*g[k]*g[l]*v*v for (i,j,k,l),v in rs.items()))
err=expand(norm-48*F.subs({v:b*b,w:n*n,d:a*a}))

if __name__=="__main__":
    p,q=reduced(red(err),[T,J],r,b,n,a,x,z)
    if q!=0:
        raise ArithmeticError(q)
    print("Lorentzian contraction checked modulo s²-3, Gauss and Codazzi.")
    print("Gauss multiplier:",factor(p[0]))
    print("Codazzi multiplier:",factor(p[1]))
    for i,j,k,l in rs:
        assert red(rs[i,j,k,l]-rs[k,l,i,j])==0
    for i,j in product(I,repeat=2):
        ric=sum(g[k]*R(k,i,k,j) for k in I)
        assert reduced(red(ric),[T,J],r,b,n,a,x,z)[1]==0
    print("Pair exchange and Ricci-flatness checked.")
