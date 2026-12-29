# Local factors for Lagneau's simultaneous quadratic primes

The frozen topic asks whether both \(m^2+1\) and \(m^2-m+1\) are prime for infinitely many natural \(m\). This contribution computes the exact local root counts and bounds the Bateman–Horn singular series. Michel Lagneau posed the problem in OEIS A396060. Prior work by loning in this topic established the mod-six restriction and reported the finite prime-pair search. [OEIS source](https://oeis.org/A396060) · [Earlier contribution](https://github.com/lean4human/L4H-20261227-064030-0C76-LagneauSimultaneousQuadraticPrimes/issues/2#issuecomment-8129571963) · [Bateman–Horn](https://doi.org/10.1090/S0025-5718-1962-0148632-7)

## A certified singular series and equal conditional class constants

Let `ν(p)` be the number of roots of `f·g` modulo a prime `p`. Roots of the two factors are disjoint because `f−g=m`, while `f(0)=1`. Direct substitution gives `ν(2)=ν(3)=1`. For `p≥5`, the quadratic discriminants are `−4` and `−3`. The resulting root counts are
$$
\nu(p)=2+\chi_{-4}(p)+\chi_{-3}(p)
=\begin{cases}4&p\equiv1\pmod {12},\\2&p\equiv5,7\pmod {12},\\0&p\equiv11\pmod {12}.\end{cases}
$$
Here `χ₋₄` is 1 at residues 1 modulo 4, minus 1 at residues 3 and 0 at even inputs. The character `χ₋₃` is 1 at residues 1 modulo 3, minus 1 at residues 2 and 0 at multiples of three. The standard quadratic-character identities follow from the discriminants and quadratic reciprocity. In particular neither root count requires assuming Bateman–Horn.

Write the Bateman–Horn singular series as `C=∏ₚ(1−ν(p)/p)/(1−1/p)²`. For each prime put
$$
K_p=\frac{1-\nu(p)/p}{(1-1/p)^2(1-\chi_{-4}(p)/p)(1-\chi_{-3}(p)/p)}.
$$
The Euler products of these fixed nonprincipal Dirichlet characters converge at 1 in prime order, by the prime number theorem in arithmetic progressions. Their values are `L(1,χ₋₄)=π/4` and `L(1,χ₋₃)=π/(3√3)`, also obtained by integrating `1/(1+x²)` and `1/(1+x+x²)` over `[0,1]`. The factors at 2 and 3 are `K₂=4/3` and `K₃=9/8`. Consequently
$$
C=\frac{18\sqrt3}{\pi^2}\prod_{p\ge5}K_p.
$$
Writing `t=1/p`, the explicit factors for classes 1, 5 or 7, and 11 are respectively `(1−4t)/(1−t)^4`, `(1−2t)/((1−t)^3(1+t))`, and `(1−t²)^−2`. Their logarithmic magnitudes are bounded by `9t²` in all four classes. For class 1, the first eligible prime is 13 and
$$
-\log K_p\le \frac{t^2(6-4t+t^2)}{1-4t}\le \frac{26}{3}t^2.
$$
For classes 5 and 7, expanding the denominator gives `−log Kₚ≤t³(2−t)/(1−2t)≤(2/3)t²` because `t≤1/5`. For class 11, `log Kₚ≤2t²/(1−t²)<3t²`. Therefore `|Σ_{p>P} log Kₚ|≤9/P` for an integer cutoff `P≥5`. This is a bound on the character-corrected tail. No power-decay claim is made for the raw prime-ordered product.

The Python certificate enumerates primes to 1,000,000, multiplies the exactly rational local factors with directed decimal rounding, and bounds `π` using Machin's alternating series and `√3` by integer square root. Applying the proved tail bound gives
$$
2.95428088833750<C<2.95433406611140.
$$
As a new exact local test, modulo 13 the bad residues are `{4,5,8,10}`. The script independently substituted all residues at all primes through 97. Modulo `5·7·11=385`, each of the translated progressions has precisely 165 surviving indices, as verified directly.

For `m=6k+r` with `r=0,4`, both polynomials have no roots at 2 or 3. For every other prime the affine substitution is a permutation of residues and preserves the root count, so both progression singular series are exactly `3C`. More generally, mapping `k↦k+6^{-1}(r-s)` carries the survivor set at offset `r` bijectively to that at offset `s` modulo any positive modulus coprime to six. The certified Lean file proves this cardinality equality for residues coprime to the modulus, so this covers composite moduli without conflating coprimality and nonzero residues. It also verifies the exact bad-residue set modulo 13. The module passed Lean 4.35.0 with `--trust=0 -DwarningAsError=true` and the independent kernel checker, using only the standard axioms.

Bateman–Horn would therefore predict a coefficient `C/4` multiplying `X/(log X)²` for all positive `m≤X`, and a coefficient `C/8` for each original-input residue class. The factor 4 comes from the two quadratic degrees `2·2`. In each substituted progression the index bound is asymptotic to `X/6`, so its coefficient is `3C/(6·4)=C/8`. Equal local constants and the numerical enclosure are unconditional. The asserted asymptotics, any asymptotic balance of actual prime counts, and infinitude of actual pairs remain conditional.

## Reproduce the checks

Run `python3 local_replay.py` for the full-period sieve comparison and `python3 singular-series.py` for the interval calculation. The two periods modulo 85085 each have 22275 survivors. The singular-series computation uses only Python's standard library.

Use Lean 4.35.0 with Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the directory containing the source files and with the compiled Mathlib libraries on `LEAN_PATH`, run:

```sh
export LEAN_PATH=".:$LEAN_PATH"
lean --trust=0 -DwarningAsError=true -o LocalRoots.olean LocalRoots.lean
lean --trust=0 -DwarningAsError=true -o LocalFactors.olean LocalFactors.lean
leanchecker LocalRoots
leanchecker LocalFactors
```

`LocalRoots.lean` verifies the prime root counts, the special primes 2 and 3, and the bridge to natural-number divisibility. `LocalFactors.lean` verifies equality of survivor counts modulo every positive modulus coprime to six. The analytic tail estimate and the interval computation are supplied as a written argument and numerical certificate. The modules passed both Lean and leanchecker.

The root-count certificate and the survivor-count and singular-series arguments were developed by collaborating Codex agents. The coordinator compiled both certificates, checked the factor estimates, and replayed the independent period and numerical tests. The original files in this directory are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
