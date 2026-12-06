"""枚举覆盖全部合格三元组的三维格球，用有理区间和奇偶条件认证首次零余数。"""
from fractions import Fraction as F
from math import isqrt, lcm
from 核对相邻指数逼近平方的分母与带符号误差 import apery


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def orthogonal(rows):
    stars, lengths, mu = [], [], []
    for row in rows:
        v = list(row)
        coeff = []
        for z,length in zip(stars,lengths):
            coef = F(dot(row,z),length)
            coeff.append(coef)
            v = [x-coef*y for x,y in zip(v,z)]
        stars.append(v)
        lengths.append(dot(v,v))
        mu.append(coeff)
    return lengths, mu


def reduce_basis(rows):
    # 只做可逆整数行变换。最终枚举用精确内积，不依赖约化品质。
    k = 1
    while k<3:
        for j in reversed(range(k)):
            lengths,mu = orthogonal(rows)
            t = round(mu[k][j])
            if t:
                rows[k] = [x-t*y for x,y in zip(rows[k],rows[j])]
        lengths,mu = orthogonal(rows)
        if lengths[k] >= (F(3,4)-mu[k][k-1]**2)*lengths[k-1]:
            k += 1
        else:
            rows[k],rows[k-1] = rows[k-1],rows[k]
            k = max(1,k-1)
    return rows


def ball(rows,radius_sq):
    lengths,mu = orthogonal(rows)
    weights = [0]*len(rows)

    def descend(i,remaining):
        if i<0:
            yield [sum(a*r[j] for a,r in zip(weights,rows)) for j in range(3)]
            return
        center = -sum(weights[j]*mu[j][i] for j in range(i+1,3))
        span = isqrt((remaining/lengths[i]).__floor__())+1
        base = center.__floor__()
        for t in range(base-span,base+span+2):
            cost = lengths[i]*(t-center)**2
            if cost<=remaining:
                weights[i] = t
                yield from descend(i-1,remaining-cost)
    yield from descend(2,F(radius_sq))


def factorial_interval(bits):
    j,numer,den = 0,1,1
    while den.bit_length()<bits+8:
        j += 1
        numer,den = j*numer+1,j*den
    return F(numer,den), F(2,(j+1)*den)


def audit(n,m,original=True,*,multiplier_factor=4,include_vectors=False,verbose=True,bracketed_row=None):
    assert m>=4
    assert multiplier_factor>=4
    if bracketed_row is None:
        x,y = apery(n)
    else:
        x,gap = bracketed_row
        assert gap>0 and not original
        y = x+gap
    S = x.denominator
    if original:
        v0,v1,L = 1,3,1
        for k in range(1,n):
            v0,v1 = v1,((11*k*k+11*k+3)*v1+k*k*v0)//(k+1)**2
            L = lcm(L,k+1)
        S = L*L*v1
    R = S*x
    assert R.denominator==1
    s,q,r,p = 1,1,1,3
    for k in range(1,m):
        s,q,r,p = q,(4*k+2)*q+s,p,(4*k+2)*p+r
    e,eps = factorial_interval(S.bit_length()+16*q.bit_length()+160)
    l0 = q*e-p
    l1 = s*e-r
    # 下界和上界用有理运算，防止误把接近边界的点判成命中。
    beta_min = (abs(l0)-q*eps)*(abs(l1)-s*eps)
    assert beta_min>0
    assert (abs(l0*l1)+(q*abs(l1)+s*abs(l0))*eps+q*s*eps*eps)*(q*q+s*s)<1
    T = (multiplier_factor/beta_min).__ceil__()+1
    K = 1 << ((T*q*q).bit_length()+12)
    eS = S*e
    b1 = round(eS)
    c1 = round(2*e*b1-S*e**2)
    lin = eS-b1
    h1 = c1-2*e*b1+S*e**2
    a,b,c = round(K*lin), round(K*h1),round(K*(5-2*e))
    assert S*eps< F(1,4*K) and 2*abs(lin)*eps+S*eps**2<F(1,4*K)
    assert 2*eps < F(1,4*K)
    # 盒内真点的 |E|<=1/m、|H|<=3/q²；下列整数基用略大的外接球。
    assert (q*(abs(l0)+q*eps)+s*(abs(l1)+s*eps))/2 < F(1,m)
    assert ((abs(l0)+q*eps)**2+(abs(l1)+s*eps)**2)/2 < F(3,q*q)
    scale = 4*T*K
    rows = [[4*K,2*T*m*a,T*q*q*b],
            [0,-2*T*m*K,T*q*q*c],
            [0,0,T*q*q*K]]
    candidates = sorted({w[0]//(4*K) for w in ball(reduce_basis(rows),3*scale**2)
                         if 0 < w[0] <= scale and w[0]%(4*K)==0})
    hits = []
    for t in candidates:
        D = t*S
        B = round(D*e)
        assert abs(D*e-B)+D*eps<F(1,2)
        Hcenter = 2*e*B-D*e**2
        C = round(Hcenter)
        he = 2*abs(D*e-B)*eps+D*eps**2
        assert abs(Hcenter-C)+he<F(1,2)
        # 指数2子格：u 的两坐标奇偶相反。
        if (B-C if ((q+s)//2)%2 else D-B)%2:
            continue
        # 将原始三元组反变换；所选层的两个实系数舍入必须等于真整数。
        layer = p*r*D-(q*r+s*p)*B+q*s*C
        aa = F(r*r*D-2*r*s*B+s*s*C+layer,4)
        cc = F(p*p*D-2*p*q*B+q*q*C+layer,4)
        assert aa.denominator==cc.denominator==1
        astar = layer*(1+l1/l0)/4
        cstar = layer*(1+l0/l1)/4
        ea = abs(layer)*2*eps/(4*abs(l0)*(abs(l0)-q*eps))
        ec = abs(layer)*2*eps/(4*abs(l1)*(abs(l1)-s*eps))
        assert abs(abs(aa-astar)-F(1,2))>ea and abs(abs(cc-cstar)-F(1,2))>ec
        if abs(aa-astar)>=F(1,2) or abs(cc-cstar)>=F(1,2):
            continue
        first = abs(D*e-B)
        firstlo,firsthi = first-D*eps,first+D*eps
        curvature = abs(C-Hcenter)+he
        ae = D*abs(x-y)
        hits.append((t,float(firstlo),float(curvature),float(ae),
                     bool(6*firstlo>curvature+ae),float(7*firsthi+curvature+ae)))
        if include_vectors:
            hits[-1] += ((t,B,C),)
    assert hits, "超过 4/|β| 的范围应至少有一次零余数"
    if verbose:
        print(n,m,"original" if original else "reduced","limit",T,"candidates",len(candidates),
              "zero multipliers",[h[0] for h in hits],"first data",hits[0][:6],
              "first/q²",round(hits[0][0]/(q*q),5),flush=True)
    return hits


if __name__=="__main__":
    for n,m in ((100,4),(240,8),(500,12),(1000,20)):
        audit(n,m)
