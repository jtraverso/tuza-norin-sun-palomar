"""Exact arithmetic accompanying the height-19 proof for split Tuza.
Run with standard Python 3. The graph arguments are in the proof note.
Rows record interval endpoints (16/entry), four rates scaled by 10^6
and four times the positive offset used in weighted Mantel.
"""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run Python in its default mode so checks are active.")

ROWS = (
(1664, 1600, 29995, 347821, 443673, 1389958, 20),
(1600, 1280, 7127, 332195, 463372, 1328768, 16),
(1280, 960, 7545, 308972, 453831, 1234941, 12),
(960, 720, 8798, 281819, 439998, 1123274, 12),
(720, 512, 10248, 243219, 417244, 972747, 8),
(512, 384, 12341, 201895, 388801, 792433, 8),
(384, 288, 14711, 153680, 307361, 614606, 4),
(288, 224, 17372, 104907, 209816, 417645, 2),
(224, 216, 21639, 94036, 188074, 376040, 2),
(216, 208, 21957, 85983, 171967, 343506, 2),
(208, 200, 22267, 77477, 154956, 306881, 2),
(200, 196, 22832, 72659, 145319, 285056, 2),
(196, 194, 23126, 70185, 140371, 273512, 2),
(194, 193, 23298, 68910, 137822, 268674, 1),
(193, 192, 23370, 67721, 135443, 264717, 1),
(192, 96, 23485, 67612, 135226, 264334, 1),
)


def check_low_band_104():
    """Certify the low-density cut for 104 r <= n^2 using rational bounds."""
    n = 30_000_000
    h = F(1, 4) - F(1, n)
    epsilon = F(1, 100_000)
    coefficient = F(25_494, 10_000)
    assert F(340, 4 * n) < epsilon

    budget = (4 + 2 * epsilon) / 104
    first_cap = F(31, 100)
    second_cap = F(183, 1000)
    assert budget < first_cap * (h - F(1, 8))
    assert budget < second_cap * (h - first_cap / 8)
    assert h > 2 * F(5, 8) * second_cap
    assert 104 * h**2 > coefficient**2
    assert 3 * epsilon + 2 + epsilon + F(3, 8) < coefficient

    @lru_cache(maxsize=None)
    def coordinates(w):
        denominator = 1 + w**2
        m = 2 * w / denominator
        k = (1 - w**2) / denominator
        v = (1 + m)**2 / 4
        return m, k, v

    def certify(left, right, bottom, top, depth=0):
        _, k_left, v_left = coordinates(left)
        m_right, k_right, v_right = coordinates(right)
        g_lower = bottom * k_right + v_left
        f_upper = ((3 + epsilon) * top * k_left
                   + (2 + epsilon) * v_right
                   + (2 + m_right**2) / 8 - bottom**2)
        if f_upper <= 0 or coefficient**2 * g_lower > f_upper**2:
            return 1, depth
        assert depth < 11, "Uncertified interval box"
        w_mid = (left + right) / 2
        t_mid = (bottom + top) / 2
        leaf_count = 0
        max_depth = depth
        for a, b in ((left, w_mid), (w_mid, right)):
            for c, d in ((bottom, t_mid), (t_mid, top)):
                count, child_depth = certify(a, b, c, d, depth + 1)
                leaf_count += count
                max_depth = max(max_depth, child_depth)
        return leaf_count, max_depth

    witness = certify(F(0), F(1), F(0), F(3))
    assert witness == (35_929, 11)
    return witness


def check_high_band():
    E = 4750
    rho = F(1,10**10)
    A = F(15,E)+rho
    cut_margins=[]
    weight_margins=[]
    assert ROWS[0][0]==1664 and ROWS[-1][1]==96
    assert all(a[1]==b[0] for a,b in zip(ROWS,ROWS[1:]))
    for lo16, hi16, bi, mi, ci, wi, vi in ROWS:
        lo, hi = F(16,lo16), F(16,hi16)
        b,m,c,w = (F(i,10**6) for i in (bi,mi,ci,wi))
        v = F(vi,4)
        c = min(c,(1-4*b)/2-rho)
        ell = max(F(1,12)-rho, F(1,4)-2*hi-rho,lo) - A
        assert 0<b<F(1,4) and 0<m<=(1-4*b)/2 and 0<c<=(1-4*b)/2-rho and w>0
        # Actual clique count at cut is ceil(bn); rho dominates the tiny rounding loss.
        for P in [F(0),b]:
            f = ell-P-rho
            rem = 1-4*P
            # amount deleted up to ceil(bn) instead of bn: in the following conservative bounds
            # use the larger rem=1-4b and smaller f=ell-b-rho. If even rem/2<c, Mantel +
            # f>c² would contradict |F|<=actual rem²/4. Thus the implications still hold.
            assert m*(rem-m) < f, ('m',lo16,P)
            assert max(c*c,(c/2)*(rem-c/2)) < f, ('c',lo16,P)
            k=min(v*(v+4),(v+1)*(v+F(8,3)))
            assert (v*rem+w)**2 < 4*k*f, ('w',lo16,P)
        cut_margin = b*c-A-rho
        assert cut_margin>0, ('cut',lo16)
        cut_margins.append(cut_margin)
        pts={F(0),b}
        kink=(lo-A)/(2*(1-m))
        if 0<kink<b: pts.add(kink)
        for P in pts:
            t=max(F(0),lo-A-2*(1-m)*P)
            q=min(t,m/3)
            surplus=max(lo/3, F(13,3)*lo-F(1,3))
            gain=surplus + F(2,3)*q*(m-F(3,2)*q)-(F(4,3)-w)*P
            margin=gain-A-5*rho
            assert margin>0, ('wt',lo16,P,margin)
            weight_margins.append(margin)
    return min(cut_margins), min(weight_margins)


def exp_bounds(x):
    """Taylor bounds at a nonnegative rational; tail ratios decrease."""
    term = total = F(1)
    assert F(0) <= x < 151
    for j in range(1, 151):
        term *= x / j
        total += term
    return total, total + term * x / 151 / (1 - x / 152)


def check_entropy():
    E = 4750
    mult, turns, e_beta = 128, 315, 46
    D0, e_init, e_ref, e_cut, K = 22_000_000_000, 58, 443, 394, 15
    R = 1000 * E
    T = turns * R
    theta = F(1, 20 * R)
    M = mult * E
    L = 2 * M
    beta = F(1, 2**e_beta * (16 * T * R)**2)
    u = F(1, 10**6)
    P = F(2, 9) * (F(1, E) - F(1, 2 * R)) - F(1, 6 * M)
    B = F(844,1000) + F(1107,1000*M)
    g = F(1385,1000) * (1-3*u)
    assert exp_bounds(2*theta*T)[1] < 2**e_beta
    assert exp_bounds(theta*T)[0] > F(25*R,18)
    assert 3*theta + F(18,25*R) + F(1,8*R) < F(1,R)
    assert 1 <= D0*u*P and 2*D0+1 < 2**37
    assert 3*L*(2*D0+1) < 2**e_init
    delta = (P*u*u)**3 / 2**57
    assert 4*delta/(P*u*u)**3 == F(1,2**55) < F(1,2**54)
    assert F(24,2**18) < F(1,10000)
    tri_count = F(M+1,36) / beta
    assert tri_count / delta < 2**e_cut
    # log2((2D0+1)k) <=37+log2(k)<=38k^2 for k>=1.
    assert 2*(3/delta**2) + 38 < 2**e_ref
    assert 18*P*exp_bounds((K-1)*g/3)[1] < B
    assert 18*P*exp_bounds(K*g/3)[0] > B
    return (P, M, 3*L, e_init, e_ref, e_cut, K, K+4)



if __name__ == "__main__":
    count, depth = check_low_band_104()
    print(f"PASS low range: {count} rational boxes, maximum depth {depth}.")
    cut, extraction = check_high_band()
    print(f"PASS high range: {len(ROWS)} rows, E=4750.")
    print(f"Minimum normalized margins: cut {cut}, extraction {extraction}.")
    P, M, scale, I, G, C, K, H = check_entropy()
    assert P == F(3347,72000000) and scale == 3_648_000
    assert 4*I <= 65536 and 2*(2+G) <= 65536 and 4*C <= 65536
    assert 2**I > 65536 and 2**C > scale
    print(f"PASS entropy: P={P}, M={M}, 3L={scale}, rounds={K}, height={H}.")
    print(f"Seed, refinement-coefficient, and cutoff exponents: {I}, {G}, {C}.")
