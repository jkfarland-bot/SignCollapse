#!/usr/bin/env python3
"""Checks of the SignCollapse statements and of the hypotheses they are applied to.

Part 1 checks the Gaussian-integer statements exhaustively on a box. Part 2 computes quartic Gauss
sums g_4(nu, c) from the definition and checks the hypotheses of the abstract statements and their
conclusions: g~(pi)^2 = -pi/|pi| at split and inert primes, twisted multiplicativity with a symbol
of square 1, g~(c)^2 = lambda_L(c) c/|c| on products of two split primes, and the Liouville identity
g(nu, c) conj(c)/|c| = lambda_L(c) (nu/c)_2 conj g(nu, c). Exact integer arithmetic in Part 1;
floating point to 1e-9 in Part 2.

Usage: python3 numerics/signcollapse_check.py
"""

import cmath
import itertools
import math
from fractions import Fraction as Fr

ok = lambda s: print("OK ", s)

# ---------------------------------------------------------------- Part 1
def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def norm(x):
    return x[0] ** 2 + x[1] ** 2

def dvd(z, x):  # z | x in Z[i]
    n = norm(z)
    a, b = mul(x, (z[0], -z[1]))
    return a % n == 0 and b % n == 0

LAM3 = (-2, 2)
OMEGA = (-1, 2)  # 1 + lambda^3

def primary(x):
    return dvd(LAM3, (x[0] - 1, x[1]))

def quarter(x):
    return (norm(x) - 1) // 4

def e(x):
    return 1 if norm(x) % 8 == 5 else 0

def C(x, y):
    return quarter(x) * quarter(y)

R = range(-13, 14)
box = [(a, b) for a in R for b in R]
P = [x for x in box if primary(x)]
for x in box:
    a, b = x
    assert primary(x) == (a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1)
for x in P:
    assert norm(x) % 4 == 1 and norm(x) % 8 in (1, 5)
    assert quarter(x) % 2 == e(x) == (x[1] // 2) % 2
    if e(x) == 0:
        assert dvd((4, 0), (x[0] - 1, x[1]))
    else:
        assert dvd((4, 0), (x[0] - OMEGA[0], x[1] - OMEGA[1]))
ok(f"primary_iff on {len(box)} elements; norm_mod_four/eight, quarter_eq_e, e_eq_im, class_dichotomy on {len(P)} primary  [EXACT]")

small = [x for x in P if norm(x) <= 85]
n = 0
for x, y in itertools.product(small, repeat=2):
    xy = mul(x, y)
    assert primary(xy) and e(xy) == (e(x) + e(y)) % 2
for b, d, dp in itertools.product(small, repeat=3):
    al = mul(d, dp)
    ex = (C(d, mul(mul(d, al), b)) + C(d, mul(d, al)) + quarter(d)
          + (quarter(mul(mul(d, al), b)) if e(dp) == 1 else 0) + C(al, mul(al, b)))
    assert ex % 2 == 0
    t = mul(mul(d, al), b)
    if e(dp) == 0:
        assert dvd((4, 0), (t[0] - b[0], t[1] - b[1]))
    else:
        t = mul(OMEGA, t)
        assert dvd((4, 0), (t[0] - b[0], t[1] - b[1]))
    n += 1
ok(f"primary_mul, e_mul, sign_collapse, class_return on {n} triples  [EXACT]")

# ---------------------------------------------------------------- sieve factor
for ns in [[2, 5], [5, 13, 17], [9, 13, 29, 37]]:
    S = range(len(ns))
    mob = sum((-1) ** len(T) * math.prod(Fr(1, ns[i]) for i in T)
              for r in range(len(ns) + 1) for T in itertools.combinations(S, r))
    lhs = math.prod(1 / (1 - Fr(1, m) ** 2) for m in ns) * mob
    assert mob == math.prod(1 - Fr(1, m) for m in ns)
    assert lhs == math.prod(1 / (1 + Fr(1, m)) for m in ns)
ok("mobius_sum, sieve_factor  [EXACT]")

# ---------------------------------------------------------------- Part 2: quartic Gauss sums
I = 1j

def e_add(x):
    return cmath.exp(2j * math.pi * x)

def is_prime(m):
    return m > 1 and all(m % k for k in range(2, int(m ** 0.5) + 1))

def primary_split_prime(p):
    """The primary primes a+bi of norm p (p = 1 mod 4)."""
    out = []
    for a in range(-int(p ** 0.5) - 1, int(p ** 0.5) + 2):
        for b in range(-int(p ** 0.5) - 1, int(p ** 0.5) + 2):
            if a * a + b * b == p and primary((a, b)):
                out.append((a, b))
    return out

def symbol_split(d, pi):
    """(d/pi)_4 for a split primary prime pi = a+bi of norm p, d in Z[i]."""
    a, b = pi
    p = norm(pi)
    r = (-a * pow(b, -1, p)) % p          # image of i in Z/p
    dm = (d[0] + d[1] * r) % p
    if dm == 0:
        return 0
    t = pow(dm, (p - 1) // 4, p)
    for k, val in enumerate([1, r, p - 1, (-r) % p]):
        if t == val:
            return [1, I, -1, -I][k]
    raise ValueError

def g4_split_product(nu, pis):
    """g_4(nu, c) for c = product of split primary primes with distinct norms, by definition."""
    c = (1, 0)
    for pi in pis:
        c = mul(c, pi)
    N = norm(c)
    s = 0
    for d in range(N):
        sym = 1
        for pi in pis:
            sym *= symbol_split((d, 0), pi)
        if sym == 0:
            continue
        z = mul(nu, (d, 0))
        z = mul(z, (c[0], -c[1]))  # nu d conj(c)
        s += sym * e_add(2 * z[0] / N)  # e(x + conj x) with x = nu d / c
    return s, c

def gt(nu, pis):
    s, c = g4_split_product(nu, pis)
    return s / math.sqrt(norm(c)), c

def unit(c):
    return complex(*c) / abs(complex(*c))

split_primes = [p for p in range(5, 400) if is_prime(p) and p % 4 == 1]
pis = [pi for p in split_primes for pi in primary_split_prime(p)]
for pi in pis:
    g, _ = gt((1, 0), [pi])
    assert abs(g * g + unit(pi)) < 1e-9
ok(f"g~(pi)^2 = -pi/|pi| at {len(pis)} split primary primes of norm < 400")

def g4_inert(q):
    """g_4(1, -q) by definition, Z[i]/q = F_{q^2}, symbol d^{(q^2-1)/4} mod q."""
    Nq = q * q
    def powmod(x, k):
        res = (1, 0)
        while k:
            if k & 1:
                res = ((res[0] * x[0] - res[1] * x[1]) % q, (res[0] * x[1] + res[1] * x[0]) % q)
            x = ((x[0] * x[0] - x[1] * x[1]) % q, (2 * x[0] * x[1]) % q)
            k >>= 1
        return res
    s = 0
    for a in range(q):
        for b in range(q):
            if a == 0 and b == 0:
                continue
            t = powmod((a, b), (Nq - 1) // 4)
            sym = {(1, 0): 1, (0, 1): I, (q - 1, 0): -1, (0, q - 1): -I}[t]
            # x = d / (-q): Re(x + conj x) = -2a/q
            s += sym * e_add(-2 * a / q)
    return s / q

inert = [q for q in range(3, 200) if is_prime(q) and q % 4 == 3]
for q in inert:
    g = g4_inert(q)
    assert abs(g * g - 1) < 1e-9 and abs(g.imag) < 1e-9
ok(f"g~(-q)^2 = 1 = -(-q)/|q|, g~(-q) real, at the {len(inert)} inert primes q < 200")

pairs = 0
small_pis = [pi for pi in pis if norm(pi) < 60]
for p1, p2 in itertools.combinations(small_pis, 2):
    if norm(p1) == norm(p2):
        continue
    g, c = gt((1, 0), [p1, p2])
    g1, _ = gt((1, 0), [p1])
    g2, _ = gt((1, 0), [p2])
    sig = g / (g1 * g2)
    assert abs(sig * sig - 1) < 1e-9                  # symbol of square 1
    assert abs(g * g - unit(c)) < 1e-9                # lambda_L = +1 for two primes
    for nu in [(1, 0), (0, 1), (1, 1), (3, 0), (1, 2)]:
        gn, _ = gt(nu, [p1, p2])
        r = symbol_split(nu, p1) * symbol_split(nu, p2)
        if r == 0:
            continue
        assert abs(gn - r.conjugate() * g) < 1e-9      # twist rule
        lhs = gn * unit(c).conjugate()
        rhs = 1 * r * r * gn.conjugate()
        assert abs(lhs - rhs) < 1e-9                    # Liouville identity
    pairs += 1
ok(f"twisted multiplicativity, squares and the Liouville identity on {pairs} products of two split primes, 5 twists")
