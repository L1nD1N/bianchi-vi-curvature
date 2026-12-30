"""Exact coefficient and rank checks. Python >= 3.10, SymPy 1.14.0.
No CAS equation solver, sampled parameter inference or floating-point arithmetic.
"""
from itertools import product
from sympy import (symbols, expand, cancel, factor, Rational, Poly, diff,
                   MutableDenseNDimArray, sqrt, Matrix, eye, reduced)
x,z,d,t,v,w,u,b,r,n,a = symbols('x z d t v w u b r n a')
U = 1 - (x*x+x*z+z*z)/3 - v - w - d
G = v*w-x*x*d/4
F = (8*d*d-6*d*v+17*d*w-19*d*x*x/2+11*d*x*z/2-2*d*z-7*d
     -3*v*x+3*v*z+12*w*w-10*w*x*x+w*x+2*w-x**3+3*x+2)
V = (2*(w+d)*x-6*v+8*w, 2*(w+d)*z+6*U-4*w-3*d,
     2*(-2+2*(w+d)+z)*d, 2*(2*(w+d)+2*x+z)*v+4*x*d,
     -4*(1-w-d+x)*w-3*x*d)
def lie(f):
    return expand(sum(diff(f,k)*s for k,s in zip((x,z,d,v,w), V)))
def check(q):
    if cancel(q) != 0:
        raise ArithmeticError(factor(q))
def fold(f):
    ans = 0
    for (ir,ib,in_,ia),c in Poly(f,r,b,n,a).terms():
        assert ir%2==0 and ib%2==in_%2==ia%2
        ans += c*U**(ir//2)*v**(ib//2)*w**(in_//2)*d**(ia//2)*(-x*d/2)**(ib%2)
    return reduced(expand(ans),[G],v,w,x,z,d)[1]
def frame():
    I = range(3)
    C = MutableDenseNDimArray.zeros(3,3,3)
    C[1,2,0], C[1,2,1], C[2,0,0] = 2*sqrt(3)*n,a,2*a
    for i,j,k in product(I,repeat=3):
        if C[i,j,k]!=0:
            C[j,i,k] = -C[i,j,k]
    def gamma(i,j,k):
        return (C[i,j,k]-C[j,k,i]+C[k,i,j])/2
    B = eye(3)+Matrix([[x,-sqrt(3)*b,0],[-sqrt(3)*b,-x-z,-sqrt(3)*r],[0,-sqrt(3)*r,z]])
    def spatial(i,j,k,l):
        return expand(sum(gamma(j,l,h)*gamma(i,h,k)-gamma(i,l,h)*gamma(j,h,k)-
                          C[i,j,h]*gamma(h,l,k) for h in I)+B[i,k]*B[j,l]-B[i,l]*B[j,k])
    def cov(i,j,k):
        return -sum(gamma(i,j,h)*B[h,k]+gamma(i,k,h)*B[j,h] for h in I)
    pairs = [(1,2),(2,0),(0,1)]
    M = Matrix(3,3,lambda i,j: spatial(*pairs[i],*pairs[j]))
    E = Matrix(3,3,lambda j,l: sum(spatial(i,j,i,l) for i in I))
    H = Matrix(3,3,lambda i,j: cov(*pairs[i],j)-cov(*pairs[i][::-1],j))
    def norm(m):
        return sum(i*i for i in m)
    check(fold((norm(M)+norm(E)-2*norm(H))/12)-F)
    # Independent trace-free Weyl dictionary of HHW, Appendix B
    P, M0 = -z/2, x+z/2
    ep = P*(1+P)-M0**2/3-b*b+r*r/2+2*n*n+3*a*a/2
    em = M0*(1-2*P)+3*r*r/2+6*n*n-3*a*a/2
    ec = -b*(1-2*P)+4*n*a
    hp = -M0*n+3*b*a/2
    hm = -3*P*n-2*M0*n-b*a/2
    hc = -(M0+9*P)*a/2+6*b*n
    check(fold(ep**2+em**2/3+ec**2+r*r*(1+x)**2+3*r*r*b*b-
               3*hp**2-hm**2-hc**2/3-3*r*r*n*n-4*r*r*a*a)-F)
    check(lie(G)-2*(4*d+4*w+z-2)*G)
    check(lie(U)-2*(2*d+2*w-x-2*z)*U)

# t=w/d > 0 here only.
sub = {w:t*d,v:x**2/(4*t)}
T = -(4*t+3)*x-2*t*z
velocity = [f.subs(sub) for f in V[:3]]+[T]
def deriv(g):
    return sum(diff(g,j)*q for j,q in zip((x,z,d,t),velocity))
def equations():
    powers = (1,1,1,2,2)
    mult = (d,2,1/t,2)
    gs = [cancel(4*t*F.subs(sub))]
    for i in range(4):
        k = (8+2*i)*(t+1)*d+powers[i]*T/t
        if i:
            k -= velocity[2]/d
        gs.append(cancel((deriv(gs[-1])-k*gs[-1])/mult[i]))
    return gs
bounds = [(4,1),(3,1),(4,2),(5,2),(6,2)]
pw = {x:-t/(1+t),z:(3+4*t)/(2*(1+t)),d:1/(4*(1+t)**2)}
tangent = [12*t*(t+1)*(3*t+5), 12*(t+1)*(12*t**3+37*t**2+35*t+11), 12*t**2+13*t-11]
def check_jets(gs):
    for g,(B,J) in zip(gs,bounds):
        check(g.subs(pw))
        check(sum(c*diff(g,q).subs(pw) for q,c in zip((x,z,d),tangent)))
        top = 0
        for (i,j,k),c in Poly(g,x,z,d).terms():
            assert i+j+2*k <= B and j <= J
            if i+j==B and k==0:
                top += c*((4*t+3)/3)**j
        check(top)
def mons(B,J):
    for k in range(B//2+1):
        for i in range(B+1-2*k):
            for j in range(min(J,B-i-2*k)+1):
                yield (i,j,k)
def rows(gs):
    for l,(g,(B,J)) in enumerate(zip(gs,bounds)):
        for i,j,k in mons(8-B,3-J):
            yield (l,i,j,k),expand(g*x**i*z**j*d**k)
def minor(gs):
    # Find independent rows in the projection deleting 1, x, x^8.
    p = 1009
    skip = [(0,0,0),(1,0,0),(8,0,0)]
    cols = [e for e in mons(8,3) if e not in skip]
    pivots,chosen = {},[]
    for name,q in rows(gs):
        c = Poly(q.subs(t,2),x,z,d,domain='ZZ').as_dict()
        a0 = [int(c.get(e,0)) % p for e in cols]
        for j in range(len(cols)):
            if a0[j]==0:
                continue
            if j not in pivots:
                inv = pow(a0[j],-1,p)
                pivots[j] = [(el*inv)%p for el in a0]
                chosen.append(name)
                break
            a0 = [(el-a0[j]*b0)%p for el,b0 in zip(a0,pivots[j])]
    if len(pivots)!=len(cols) or len(cols)!=70:
        raise ArithmeticError('rank certificate failed')
    # The following determinant also fixes the exact ordering used in the paper.
    vv=[]
    omitted=[]
    for j,(name,g) in enumerate(rows(gs),1):
        if name not in chosen:
            omitted.append(j)
            continue
        q=Poly(g.subs(t,2),x,z,d,domain='ZZ').as_dict()
        vv.append([int(q.get(e,0)) % p for e in cols])
    det=1
    for i in range(len(vv)):
        k=next(k for k in range(i,len(vv)) if vv[k][i])
        if k!=i:
            vv[i],vv[k]=vv[k],vv[i]
            det=-det
        det=det*vv[i][i] % p
        for j in range(i+1,len(vv)):
            c=vv[j][i]*pow(vv[i][i],-1,p)
            vv[j]=[(s-c*y)%p for s,y in zip(vv[j],vv[i])]
    if det!=703 or omitted!=[44,45,46,58,60,61,71]:
        raise ArithmeticError('minor mismatch')
    print('Omitted rows:',omitted,'determinant mod 1009:',det)
    return chosen,cols
def faces():
    # HO face and type II
    ho = {x:0,v:0,w:0,z:(8*d*d-7*d+2)/(2*d)}
    check(F.subs(ho))
    check(lie(F).subs(ho)-3*(3*d-2)*(4*d-1)**2)
    ii = {d:0,v:0}
    f = F.subs(ii)
    g = cancel(lie(F).subs(ii)/(2*w))
    from sympy import resultant
    check(resultant(f,g,w)+216*(x+1)*(1211*x**5+385*x**4-616*x**3-2416*x**2-1424*x-256))
    check(lie(F).subs({d:0,w:0}))
    # Constant t
    Z = -(4*t+3)*x/(2*t)
    D = ((8*t*t+18*t+9)*x*x-8*t*t)/(4*t*t*(2*t+1))
    check(deriv(T).subs(z,Z)+6*t*(2*t+1)*(d-D))
    B = cancel(F.subs(sub).subs({z:Z,d:D}))
    Poly(B,x)
    check(B.subs(x,0)-4*(4*t+3)*(3*t+4)/(2*t+1)**2)
    check(velocity[0].subs(z,Z).subs(d,(2-Z)/(2*(t+1)))-2*(x+4)*((t+1)*x+t)/(1+t))
    for f in [F,*V]:
        check(f.subs(sub).subs(pw))
        check(f.subs({x:0,z:Rational(2,3),v:0,w:0,d:Rational(2,3)}))
if __name__ == '__main__':
    frame()
    print('Gauss/Codazzi, HHW, constraints: OK')
    gs = equations()
    check_jets(gs)
    print('Five jets and three universal dependencies: OK')
    chosen,cols = minor(gs)
    print('Rows:',len(list(rows(gs))), 'columns:',len(list(mons(8,3))), 'rank lower bound:',len(chosen))
    faces()
    print('Constant ratio, faces and converse identities: OK')
