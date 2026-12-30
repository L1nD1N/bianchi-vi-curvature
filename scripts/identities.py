"""Exact secondary checks of the field and the identities in the paper.

Requires SymPy. No output of this program is imported by Lean.
"""
from sympy import Matrix, Rational as Q, diff, expand, sqrt, symbols, simplify
import sympy

x,z,r,b,n,a = coord = symbols('x z r b n a', real=True)
S = a**2+n**2
sigma = (x**2+(-x-z)**2+z**2)/6 + r**2 + b**2
G = 3*(sigma+S-1)
J = 2*b*n+x*a
K = 2*S-x-2*z
F = (2*S*x-6*b**2+8*n**2, 2*S*z+6*r**2-4*n**2-3*a**2,
     K*r, (2*S+2*x+z)*b-4*n*a, -2*(1-S+x)*n+3*b*a, (-2+2*S+z)*a)
dx,dz,dr,db,dn,da = F
t1 = dict(zip(coord,(2,-1,0,0,0,0)))
t2 = dict(zip(coord,(-1,-1,0,0,0,0)))
t3 = dict(zip(coord,(-1,2,0,0,0,0)))
rt = dict(zip(coord,(0,Q(2,3),sqrt(Q(5,27)),0,0,sqrt(Q(2,3)))))
D,P,M,L,E,V = 2-z-a, x+z/2-3*a/2, b-n, b+n, 2*S-a, z-x+3*a
count = 0


def dot(p):
    return sum(diff(p,v)*f for v,f in zip(coord,F))


def zero(p):
    global count
    remainder = expand(p)
    if remainder != 0 and simplify(remainder) != 0:
        raise ArithmeticError(str(p))
    count += 1


print('SymPy',sympy.__version__)
zero(dot(G)-4*S*G+3*a*J)
zero(dot(J)-(4*S-2+z)*J)
zero(-dx-dz-(2*S*(-x-z)+6*b**2-6*r**2-4*n**2+3*a**2))
for point in (t1,t2,t3,rt):
    for f in (G,J,*F):
        zero(f.subs(point))
zero(K.subs(t3)+3)
zero(K.subs(t2)-3)
print('Constraints, trace, equilibria and the signed coefficients at T2 and T3 verified.')
zero(dot(V).subs({a:0,n:0,b:0,x:-1})-6*r**2)
zero(dot(V).subs({a:0,n:0,r:0,z:-1})-6*b**2)
zero(dot(b**2)-2*(2*S+2*x+z)*b**2-4*x*a**2+4*a*J)
zero(D-D**2/4-P**2/3-M**2-r**2-J+G/3)
zero(L**2-M**2+2*a*x-2*J)
zero(E+a*P+a*D/2+L*M-M**2-J)
zero(dot(D)-(2*S+a)*D+6*r**2)
zero(dot(P)-2*S*P+6*L*M-3*a*D/2-3*r**2)
zero(dot(M)-(2*S-D/2)*M-(2*P+D/2)*L)
zero(dot(L)-(E-D/2)*L-(D/2+7*a+2*P)*M)
zero(da-(E-D)*a)
zero(dot(D-2*r**2)-(2*S+a)*D+(6+4*K)*r**2)
Z = (1-z/2)**2-a**2/4
zero(4*Z-D*(2-z+a))
zero(dot(Z)-4*S*Z+3*(2-z)*r**2)
print('Selection, endpoint comparison, wave coordinates and the OT factorization verified.')
H = 3*b**2+4*n**2-4*a*b*n
hB,hN,hC = 12*n**2+12*x+6*z,16*n**2+32*a**2-16*x-16,16*a-24*a*S-8*a*z
zero(dot(H)-hB*b**2-hN*n**2-hC*b*n)
u,v = z-Q(2,3), a**2-Q(2,3)
I = 4*u**2+12*u*v+23*v**2
A,C,B = Q(16,3)-16*u+16*v,16+164*v,Q(92,3)+184*v
zero((dot(I)-A*u**2-B*v**2-C*u*v-2*(8*u+12*v)*G).subs({x:0,n:0,b:0}))
print('Both source tests verified.')
p,m,l,h,s,ell = symbols('p m l h s ell')
base = {x:2*a-1,z:2-a,r:0,n:ell/2,b:ell/2}
circle = ell**2+4*a**2-2*a
zero((4*a-1)**2+4*ell**2-1-4*circle)
zero((K-a+3).subs(base)-circle/2)
zero((2*S-a).subs(base)-circle/2)
zero((2*S*p-6*ell*m).subs(base)*2*p + 6*m*(2*S*m+2*ell*p).subs(base)
     - (2*a+circle)*(p**2+3*m**2))
d = Matrix([p+2*h,-h,s,(l+m)/2,(l-m)/2,h])


def linearized(g):
    return (Matrix([g]).jacobian(coord).subs(base)*d)[0].expand()


zero(linearized(J)-ell*l-a*p-(4*a-1)*h)
zero(linearized(dot(P))-(a*p-6*ell*m)-circle*p/2)
zero(linearized(dot(M))-(a*m+2*ell*p)-circle*m/2)
zero(linearized(dr)-(a-3)*s-circle*s/2)
zero(linearized(E)-((4*a-1)*h+ell*l-ell*m))
zero(linearized(da)-linearized(E)*a-h*circle/2)
zero(linearized(dot(L))-linearized(E)*ell-7*a*m-l*circle/2)
print('Tangent equations and the nonsingular second projection coordinate verified.')
print('PASS:',count,'exact identities or evaluations.')
