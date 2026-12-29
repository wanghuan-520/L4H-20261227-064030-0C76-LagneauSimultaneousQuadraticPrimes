#!/usr/bin/env python3
"""Certified Bateman–Horn local product for the two polynomials in A396060."""

from decimal import Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import isqrt
from time import perf_counter

CUTOFF = 1_000_000
PRECISION = 48
lower = Context(prec=PRECISION, rounding=ROUND_FLOOR)
upper = Context(prec=PRECISION, rounding=ROUND_CEILING)


def primes_through(bound):
    flags = bytearray(b"\1") * (bound + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            count = (bound - p * p) // p + 1
            flags[p * p::p] = b"\0" * count
    return (p for p, flag in enumerate(flags) if flag)


def local_roots(p):
    return [x for x in range(p) if (x * x + 1) * (x * x - x + 1) % p == 0]


def root_count(p):
    if p in (2, 3):
        return 1
    return {1: 4, 5: 2, 7: 2, 11: 0}[p % 12]


def factors(p):
    return {
        1: ((p - 4) * p**3, (p - 1)**4),
        5: ((p - 2) * p**3, (p - 1)**3 * (p + 1)),
        7: ((p - 2) * p**3, (p - 1)**3 * (p + 1)),
        11: (p**4, (p * p - 1)**2),
    }[p % 12]


def decimal_exact_ratio(ctx, x):
    return ctx.divide(x.numerator, x.denominator)


def arctan_inverse_interval(denominator, terms=40):
    partial = sum(
        (Fraction((-1)**k, (2 * k + 1) * denominator**(2 * k + 1))
         for k in range(terms)), Fraction()
    )
    next_term = Fraction((-1)**terms, (2 * terms + 1) * denominator**(2 * terms + 1))
    return min(partial, partial + next_term), max(partial, partial + next_term)


def leading_factor_interval():
    # Machin's identity for π and integer square root bounds for √3.
    arctan5_lo, arctan5_hi = arctan_inverse_interval(5)
    arctan239_lo, arctan239_hi = arctan_inverse_interval(239)
    pi_lo = 16 * arctan5_lo - 4 * arctan239_hi
    pi_hi = 16 * arctan5_hi - 4 * arctan239_lo
    scale = 10**PRECISION
    sqrt_floor = isqrt(3 * scale**2)
    sqrt_lo = Fraction(sqrt_floor, scale)
    sqrt_hi = Fraction(sqrt_floor + 1, scale)
    return 18 * sqrt_lo / pi_hi**2, 18 * sqrt_hi / pi_lo**2


def check_quotient_in_residue_classes():
    modulus = 5 * 7 * 11
    counts = []
    for r in (0, 4):
        count = sum(
            1 for k in range(modulus)
            if all(((6 * k + r)**2 + 1) * ((6 * k + r)**2 - 6 * k - r + 1) % p
                   for p in (5, 7, 11))
        )
        counts.append(count)
    assert counts == [165, 165]
    print(f"survivors modulo {modulus} for r=0,4: {counts}")


def main():
    started = perf_counter()
    completed = False
    try:
        for p in primes_through(97):
            assert len(local_roots(p)) == root_count(p)
        print(f"Roots checked by direct substitution through p=97. At p=13: {local_roots(13)}.")
        check_quotient_in_residue_classes()
        coefficient_lo, coefficient_hi = leading_factor_interval()
        product_lo = decimal_exact_ratio(lower, coefficient_lo)
        product_hi = decimal_exact_ratio(upper, coefficient_hi)
        prime_count = 0
        for p in primes_through(CUTOFF):
            if p < 5:
                continue
            num, den = factors(p)
            product_lo = lower.multiply(product_lo, lower.divide(num, den))
            product_hi = upper.multiply(product_hi, upper.divide(num, den))
            prime_count += 1
        # If the logarithmic tail is at most 9/CUTOFF in magnitude, its
        # exponential is between 1 - 9/CUTOFF and (1 - 9/CUTOFF)^(-1).
        correction = Fraction(CUTOFF - 9, CUTOFF)
        constant_lo = lower.multiply(product_lo, decimal_exact_ratio(lower, correction))
        constant_hi = upper.divide(product_hi, decimal_exact_ratio(lower, correction))
        print(f"primes p >= 5 through {CUTOFF}: {prime_count}")
        print(f"adjusted partial product in [{product_lo}, {product_hi}]")
        print(f"C in [{constant_lo}, {constant_hi}]")
        print(f"C/4 in [{lower.divide(constant_lo, 4)}, {upper.divide(constant_hi, 4)}]")
        print(f"C/8 in [{lower.divide(constant_lo, 8)}, {upper.divide(constant_hi, 8)}]")
        completed = True
    finally:
        print(f"elapsed = {perf_counter()-started:.3f}s, stop = {'complete' if completed else 'failed'}")


if __name__ == "__main__":
    main()
