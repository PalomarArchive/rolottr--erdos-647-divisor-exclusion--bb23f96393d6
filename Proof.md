# An interval for the divisor-count question

Let τ(m) count positive divisors of positive m. Put τ(0) = 0. Write
G(n) for max over 0 ≤ m < n of m + τ(m) ≤ n + 2. All variables are naturals.
The question asks whether some n > 24 satisfies G(n).

The interval claim is

    L < n ≤ H  implies  ¬G(n),
    L = 100000000000000000000000,
    H = 104000000000000000000000.

There is no premise about n ≤ L. The Lean proof uses Mathlib's
ArithmeticFunction.sigma at exponent zero. In particular σ 0 m is the cardinality
of Nat.divisors m. The extra term at m = 0 is zero. At n = 24, m = 20 and m = 22
attain 26. At n = 25, m = 24 gives 32. For n positive, k = n − m takes positive
m < n bijectively to 1 ≤ k < n. Hence G(n) is equivalent to τ(n − k) ≤ k + 2
for every such k. Equality is allowed.

## Divisor test and formal scope

Suppose d divides m = n − k, k > 0 and d² < m. Put q = m/d. Each divisor x of d
gives divisors x and qx of m. The first group is ≤ d and the second group is ≥ q > d.
Both maps are injective. Thus τ(m) ≥ 2τ(d), without any coprimality assumption
on d and q. A certificate consists of k,d with the above properties and 2τ(d) ≥ k + 3.
All computations below construct only these certificates.

Barrier.lean proves the equivalence, the bound and the rejection implication.
For n > 100000 it proves G(n) implies W = 360360 divides n. At each step
write n = wq and split q modulo the next factor p. For each nonzero residue a,
take a k and a d dividing both wp and wa − k. The source checks every such
choice, including d² < n − k. The steps multiply w = 1 successively by
2, 2, 2, 3, 3, 5, 7, 11, 13. Only residue zero can remain at each step.
The external checker also tests all 360359 nonzero residues directly.

Barrier.Covered L H asks for a certificate for every multiple of W in (L,H].
Barrier.interval deduces the interval claim from that hypothesis. Barrier.transfer
proves, for any upper endpoint ≥ L and with that coverage, that the original
existential is equivalent to the disjunction of the two residual existentials
on (24,L] and above the upper endpoint. The coverage for the whole interval is
a computation outside Lean. The local project has no dependency on the proof
of the upstream declaration.

Ends.lean has separate statements for (L,L+10^9] and (H−10^9,H].
For each 32 consecutive multiples of W, a natural number stores a stream of
base-65536 digits, least significant digit first. The first digit d specifies
k = n mod d and the next ceil((k+3)/2) digits give strictly increasing positive
divisors of d. The recursion advances by W. The block proof checks positivity,
divisibility and the strict square inequality, and counts the listed divisors.
The kernel evaluates the inputs. The source generator supplies no axiom.

## Complete residue partition

For a residue r mod m, every n in the class has
gcd(m,n−k) = gcd(m,|r−k|). Write this value as d. Work with k = 1,...,120
and D = 300000000000. For all computations k ≤ 1200 and D² < L − 1200,
so any d ≤ D meets the strict square condition. For m = W, r = 0 the gcd
is gcd(W,k), and the checker computes τ for every integer up to W by
counting divisors. For m a multiple of W and n ≡ 0 mod W we have
gcd(m,n−k) ≤ (m/W) gcd(W,k) ≤ 120m/W.

Lift each residue to r + jm mod mp for **every** j = 0,...,p−1. These children
partition the parent by Euclidean division, including at the endpoints. Each gcd
stays fixed or becomes dp. It becomes dp exactly when dp divides r + jm − k.
If e is the exponent of p in d, then τ(dp) = τ(d)(e+2)/(e+1).
This follows by choosing the exponent of p among 0,...,e+1 independently
of a divisor of the part prime to p. Discard a class if some 2τ(d) ≥ k + 3.
No gcd exceeds D since the final modulus M = 57761421157440 is W times
2³ · 3 · 17 · 19 · 23 · 29 · 31. Once the inequality holds, subsequent lifts
preserve it. The producer may skip a lift test when 4τ(d) < k + 3 since
τ(dp) ≤ 2τ(d). It computes divisor counts by trial division. The checker
changes the factor order and tracks the exact exponent updates. Neither program
reads a precomputed residue table.

For each final r, the checker uses l = floor((L−r)/M), h = floor((H−r)/M).
Set b = lM+r. The positions in this class are exactly n = b+Mu, 1 ≤ u ≤ h−l.
The producer instead starts at L+1+((r−L−1) mod M), using a nonnegative remainder,
and uses position zero for this first term. Empty rows contribute nothing.

## Prime filters

For each prime p from 37 through 1021, p is coprime to M. For every k retained
for testing, d = gcd(M,|r−k|) stays fixed throughout the row. If dp ≤ D and
4τ(d) ≥ k + 3, then the single congruence n ≡ k mod p certifies d' = dp.
Indeed τ(dp) = 2τ(d) and dp divides n − k. The programs exclude only the union
of these congruences. A collision of two forbidden residues needs only one
certificate. No converse or probabilistic primality test is involved.

In check.cpp set Q = 37·43. Write u = a + Qt uniquely with 1 ≤ a ≤ Q and t ≥ 0.
Test the two factors directly on a. For each other prime p ≤ 239 define the
periodic bit at i to mean that b+MQi avoids every forbidden residue mod p.
The bit for t must therefore be read at t+a/Q mod p, where division denotes
a modular inverse. The entry at index j of the word table holds the 64 bits
at 64j,...,64j+63. The construction advances a window by one bit and writes
the word at index i/64 mod p. It copies the periodic prefix after the table.
Start at word index a/(64Q) mod p. Advance by 64 words per tile modulo p.
Bitwise conjunction retains exactly the positions that pass all these tests.
Ignore padding past floor((h−l−a)/Q). Test larger primes directly at u mod p.

In search.cpp Q = 37·41 and the zero-based row position is x+Qt with
0 ≤ x < Q. The producer solves for the forbidden position from each k using
the inverse of M mod p. For primes 43 through 251 it divides that position
by Q mod p and clears every corresponding bit in a period of 8p bits.
The byte offset starts at x/(8Q) mod p and advances by 512 bytes modulo p.
The byte period is p since 8 is invertible. Every tile represents 4096 positions.
Other primes use direct position tables. No correctness argument requires the
two programs to have the same intermediate tile counts.

## Individual checks

For each position left after all prime tests, start again with all 120 gcds.
In ascending order of the same extra primes, multiply d by p when p divides
n−k and the product fits D. The primes are distinct and absent from M, so
each multiplication doubles τ. The checker tests the resulting individual
certificate again by trial division and direct remainder. If no such k succeeds,
use the explicit (n,k,d) row in certificate.txt. The checker tests every row
before the scan, consumes each exactly once, and rejects any missing or unused
row. The producer looks for these extra certificates by accumulating prime
powers up to the cap for k ≤ 1200 and primes ≤ 65536. The validity of an
explicit certificate does not depend on that search method.

The header fields are the tag range, L, H, number of final residue classes,
total positions before the prime tests, number after all single-prime tests,
sum of n−L at those positions, and number of explicit certificates. The checker
recomputes the totals. Totals and hashes serve as diagnostics. Coverage follows
from the enumeration and pointwise tests, independent of collision resistance.

## Integer bounds

Both programs require 64-bit unsigned words and unsigned 128-bit arithmetic.
The producer also requires little-endian byte order. The largest lifted modulus
is M < 2^46, and even doubled it fits 64 bits. In a row h < 2·10^9 and h−l
< 70000000. Residue multiplications in the inverse tables use primes ≤ 1021,
Q ≤ 1591 and strides at most 64Q, within signed 32 bits. Prime tests use
products of divisors capped at D and factors ≤ 65536, below 2^55. The producer
uses floor(2^32/p) to reduce unsigned 32-bit u. The estimated quotient is
at most floor(u/p) and short by less than one before rounding, so one
conditional subtraction suffices. That product fits 64 bits. The checker uses
ordinary remainders. Every positive d ≤ D has at most 2 floor(sqrt(D)) divisors
by pairing, so the counts and their small multiples fit signed 32 bits.
Squares of large d, numbers n, address products and the sum use 128 bits.
Even the number of W multiples, less than 1.12·10^16, times H−L is below 2^126.
The checker limits decimal fields to 36 digits and bounds values before
narrowing. Allocation sizes are fixed or checked. No floating-point number
affects a mathematical decision.
