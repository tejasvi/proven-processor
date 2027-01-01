"""Operand pairs whose product has a run of zero digits, so that a carry runs through many nibbles of the multiplier's last adder.

    python chains.py OUT.json [top]

For every pair j < k of hexadecimal places: products a * b (64 bits) with zero digits in places j + 1 to k - 1 (a help for choosing programs).
With "top": only j < 8 and k > 12, and digit k is 1, 2, 4 or 8 (the carry runs through the low bits of that digit as well)."""
import json
import random
import sys


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


SMALL = [p for p in range(2, 3000) if all(p % q for q in range(2, int(p**0.5) + 1))]


def factor(n, g, limit=60000):
    """Prime factors, or None when it takes too long."""
    fs = []
    for p in SMALL:
        while n % p == 0:
            fs.append(p)
            n //= p
    todo = [n] if n > 1 else []
    while todo:
        m = todo.pop()
        if is_prime(m):
            fs.append(m)
            continue
        c, x, steps, d = g.randrange(1, m), g.randrange(m), 0, 1
        y, prod = x, 1
        while d == 1:
            for _ in range(64):
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                prod = prod * abs(x - y) % m
            from math import gcd
            d = gcd(prod, m)
            steps += 64
            if steps > limit:
                return None
        if d == m:
            return None
        todo += [d, m // d]
    return fs


def split32(n, g):
    """n as a product of two 32-bit numbers, if it can be found."""
    fs = factor(n, g)
    if fs is None:
        return None
    for _ in range(300):
        a = 1
        g.shuffle(fs)
        for f in fs:
            if a * f < 1 << 32:
                a *= f
        if n // a < 1 << 32:
            return a, n // a
    return None


def main():
    g = random.Random(5)
    out = {}
    special = len(sys.argv) > 2
    for j in range(2, 8) if special else range(16):
        for k in range(13, 16) if special else range(j + 2, 17):
            for t in range(400 if special else 24):
                for _ in range(400):
                    low, top = g.randrange(1, 16 ** (j + 1)), g.randrange(0, 16 ** (16 - k)) if k < 16 else 0
                    if (special or g.random() < 0.3) and k < 16:
                        top = top & ~15 | g.choice((1, 2, 4, 8, 8, 4, 12) if special else (1, 2, 4, 8, 0))
                    n = top * 16**k + low
                    if n == 0:
                        continue
                    if k <= 8:                                      # the low half: one factor from the other
                        b = g.randrange(1 << 32) | 1
                        a = (n & 0xFFFFFFFF) * pow(b, -1, 1 << 32) & 0xFFFFFFFF
                    elif j >= 7:                                    # the high half: the high word is chosen
                        hi = n >> 32
                        if hi == 0:
                            a, b = g.randrange(1, 1 << 16), g.randrange(1, 1 << 16)
                        else:
                            b = g.randrange(hi + 1, 1 << 32) if hi + 1 < 1 << 32 else 0
                            if not b:
                                continue
                            a = -(-(hi << 32) // b)
                        if a >= 1 << 32:
                            continue
                    else:
                        r = split32(n, g)
                        if r is None:
                            continue
                        a, b = r
                    p = a * b
                    if any(p >> 4 * c & 15 for c in range(j + 1, k)):
                        continue
                    out[f"{j}.{k}.{t}"] = [g.choice(("mul", "mulhu", "mulhu", "mulh", "mulhsu")), a, b, None]
                    break
        print("from place", j, "pairs", len(out), flush=True)
    json.dump(out, open(sys.argv[1], "w"))


if __name__ == "__main__":
    main()
