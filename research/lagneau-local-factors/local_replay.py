from collections import Counter
from math import isqrt, prod


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def excluded(n, p):
    return (n * n + 1) % p == 0 or (n * n - n + 1) % p == 0


classes = Counter()
for p in filter(is_prime, range(5, 998)):
    count = sum(excluded(x, p) for x in range(p))
    expected = {1: 4, 5: 2, 7: 2, 11: 0}[p % 12]
    assert count == expected, (p, count, expected)
    for residue in (0, 4):
        assert sum(excluded(6 * x + residue, p) for x in range(p)) == count
    classes[p % 12] += 1

assert [x for x in range(6) if not any(excluded(x, p) for p in (2, 3))] == [0, 4]
primes = (5, 7, 11, 13, 17)
period = prod(primes)
admissible = [
    sum(not any(excluded(6 * x + residue, p) for p in primes) for x in range(period))
    for residue in (0, 4)
]
prediction = prod(p - {1: 4, 5: 2, 7: 2, 11: 0}[p % 12] for p in primes)
assert admissible == [prediction, prediction]
print(f"primes 5 to 997 audited: {sum(classes.values())}, counts by class: {sorted(classes.items())}")
print(f"complete period {period}: allowed counts {admissible}, CRT value {prediction}")
