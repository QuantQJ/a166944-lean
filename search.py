#!/usr/bin/env python3
"""OEIS A166944 by jump-skipping.

a(1)=2; a(n)=a(n-1)+gcd(n,a(n-1)) (n even), a(n-1)+gcd(n-2,a(n-1)) (n odd).
While no step has gcd>1 after index n0, a(n-1)=n+u with u=a(n0)-n0-1 fixed, so the step at n has
gcd(n,u) (n even) or gcd(n-2,u+2) (n odd).  The next step with gcd>1 is therefore determined by
the prime factors of u and u+2, and all steps in between add 1.
"""
import sys, json, time
from math import gcd
from sympy import factorint, isprime

def next_jump(n0, a0):
    u = a0 - n0 - 1; v = u + 2
    best = None
    if u == 0:
        n = n0 + 1 if (n0 + 1) % 2 == 0 else n0 + 2
        best = n
    else:
        for p in factorint(abs(u)):
            if p == 2:
                n = n0 + 1 if (n0 + 1) % 2 == 0 else n0 + 2
            else:
                n = (n0 // (2 * p) + 1) * 2 * p          # least even multiple of p above n0
            if best is None or n < best: best = n
    if v == 0:
        n = n0 + 1 if (n0 + 1) % 2 == 1 else n0 + 2
        if best is None or n < best: best = n
    else:
        for q in factorint(abs(v)):
            if q == 2: continue
            # least odd n > n0 with n = 2 (mod q): n-2 odd multiple of q
            m = (n0 - 2) // q + 1
            if (m * q) % 2 == 0: m += 1
            n = m * q + 2
            if n <= n0: n += 2 * q
            if best is None or n < best: best = n
    n = best
    aprev = a0 + (n - 1 - n0)
    g = gcd(n, aprev) if n % 2 == 0 else gcd(n - 2, aprev)
    assert g > 1
    return n, g, aprev + g

def brute(N):
    a = 2; out = []
    for n in range(2, N + 1):
        g = gcd(n, a) if n % 2 == 0 else gcd(n - 2, a)
        a += g
        if g > 1: out.append((n, g, a))
    return out

if __name__ == "__main__":
    if sys.argv[1] == "check":
        N = int(sys.argv[2]); ref = brute(N)
        n, a = 1, 2; got = []
        while True:
            n, g, a = next_jump(n, a)
            if n > N: break
            got.append((n, g, a))
        print("jumps", len(ref), "match", ref == got); sys.exit(0)
    limit_s = float(sys.argv[2]); out = open(sys.argv[3], "a")
    n, a, rec, k, jumps, t0 = 1, 2, 1, 0, 0, time.time()   # d(k)=1 steps never set a record above 1 after n=2
    while time.time() - t0 < limit_s:
        n, g, a = next_jump(n, a); jumps += 1
        if g > rec:
            rec = g; k += 1
            row = dict(k=k, n=str(n), R=str(g), digits=len(str(g)), R_prime=bool(isprime(g)),
                       Rm2_prime=bool(isprime(g - 2)), at_R_plus_2=(n == g + 2), jumps=jumps,
                       secs=round(time.time() - t0, 1))
            out.write(json.dumps(row) + "\n"); out.flush()
