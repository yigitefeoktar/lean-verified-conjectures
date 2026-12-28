# Lean-verified conjectures

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25685013.svg)](https://doi.org/10.5281/zenodo.25685013)

Small open conjectures, mostly observations that OEIS entries list as empirical ("Empirically …"
or "It appears that …"), settled for all n and checked by the Lean 4 proof assistant with
Mathlib. A result is listed here only when Lean accepts the whole proof.

**Choosing open problems to work on?** Every result below is also listed in
[`results.json`](results.json), with the OEIS number, the quoted question, the outcome and the
Lean claim, so that people and automated tools can skip problems that are already settled. The
same list is on the website: <https://yigitefeoktar.github.io/lean-verified-conjectures/>.

## Results

| OEIS | Observation (quoted from the entry) | Result | Proof |
| :--- | :--- | :--- | :--- |
| [A394343](https://oeis.org/A394343) | "Empirically every term k > 5 also satisfies k == 2 (mod 6) (checked to 10000)." | Proved | [proofs/A394343.md](proofs/A394343.md) |
| [A375485](https://oeis.org/A375485) | "Empirically, if 2^k <= n < 2^(k+1) then a(n) + a(A054429(n)) only depends on k." | Proved | [proofs/A375485.md](proofs/A375485.md) |
| [A377464](https://oeis.org/A377464) | "Empirically, a(A075930(n)) == 1 (mod 2)." | Proved | [proofs/A377464.md](proofs/A377464.md) |
| [A383776](https://oeis.org/A383776) | "It appears that for n >= 2 a(n-2) is the number of lattice points in the n-dimensional lattice polytope defined … by the equations x_i >= 0 for every i, sum_i x_i <= n and x_1 + x_2 <= 2." | Proved | [proofs/A383776.md](proofs/A383776.md) |
| [A387911](https://oeis.org/A387911) | "It appears that for n > 1 the number of n-digit terms is A229127(n)." | Proved | [proofs/A387911.md](proofs/A387911.md) |
| [A395426](https://oeis.org/A395426) | "It appears that T(n,k) = 2^(n*k) - 2^(n*(k-1)) - 2^((n-1)*k) + 2^((n-1)*(k-1)) + 1." | Proved | [proofs/A395426.md](proofs/A395426.md) |
| [A241807](https://oeis.org/A241807) | "a(n) = A014206(n)/period 16: repeat 2, 4, 4, 2, 2, 16, 4, 2, 2, 4, 4, 2, 2, 8, 4, 2 (conjectured)." | Proved | [proofs/A241807.md](proofs/A241807.md) |
| [A328881](https://oeis.org/A328881) | "It appears that, when odd, a(n) is never a multiple of 5." | Proved | [proofs/A328881.md](proofs/A328881.md) |
| [A372313](https://oeis.org/A372313) | "Conjecture: if A(n,1) is congruent to 33 (mod 100), then all terms on the n-th row are congruent to 33 (mod 100)." | Proved | [proofs/A372313.md](proofs/A372313.md) |
| [A384162](https://oeis.org/A384162) | "Conjecture: a(n) = n * A342168(n-1)." | Disproved (fails at n = 2) | [proofs/A384162.md](proofs/A384162.md) |
| [A391598](https://oeis.org/A391598) | "Are there any such primes that occur for more than one (x,y) pair?" | Proved | [proofs/A391598.md](proofs/A391598.md) |
| [A392210](https://oeis.org/A392210) | "It appears that a(2*n-1) is even for n > 1." | Proved | [proofs/A392210.md](proofs/A392210.md) |
| [A386623](https://oeis.org/A386623) | "a(1) = 1 and a(7) = 1925 have k - A224787(k) = 1.  Are there any others?" | Proved | [proofs/A386623.md](proofs/A386623.md) |
| [A398180](https://oeis.org/A398180) | "A193657(n) = row sums of row n" | Disproved | [proofs/A398180.md](proofs/A398180.md) |
| [A391636](https://oeis.org/A391636) | "Are there any terms that are not of the form 36*10^j or 1314*10^j, with j >= 0?" | Proved | [proofs/A391636.md](proofs/A391636.md) |
| [A377278](https://oeis.org/A377278) | "Conjecture: Row sums of the harmonic triangle are A204243(n) / A005329(n)." | Proved | [proofs/A377278.md](proofs/A377278.md) |
| [A378145](https://oeis.org/A378145) | "Conjecture: Sum_{i=0..n-k} binomial(i+m-1, i) * T(n, i+k) = T(n+m, m+k) for m > 0. Conjecture: Sum_{k=0..n} (1 + floor(k/2)) * T(n, k) = A000108(n+1)." | Proved | [proofs/A378145.md](proofs/A378145.md) |
| [A378277](https://oeis.org/A378277) | "Conjecture: Alt. row sums of the harmonic triangle are Fibonacci(n-2) / Fibonacci(n+1), where Fibonacci(-1) = 1." | Proved | [proofs/A378277.md](proofs/A378277.md) |
| [A386776](https://oeis.org/A386776) | "Are there any composite n with a(n) = 2?" | Proved | [proofs/A386776.md](proofs/A386776.md) |
| [A395419](https://oeis.org/A395419) | "It appears that the even terms are twice A383268." | Proved | [proofs/A395419.md](proofs/A395419.md) |
| [A401105](https://oeis.org/A401105) | "Questions: 1) Does every odd prime appear in at least one pair in this sequence?" | Disproved | [proofs/A401105.md](proofs/A401105.md) |
| [A384233](https://oeis.org/A384233) | "Conjecture: T(n,2) = A061345(n)." | Proved | [proofs/A384233.md](proofs/A384233.md) |
| [A387914](https://oeis.org/A387914) | "When n+1 >= 5 is prime, a(n) seems to be divisible by n+1." | Proved | [proofs/A387914.md](proofs/A387914.md) |
| [A392001](https://oeis.org/A392001) | "Apparently A045979 \ {1, 13} is a subsequence." | Disproved | [proofs/A392001.md](proofs/A392001.md) |
| [A376082](https://oeis.org/A376082) | "Apparently, a(2*k) = A001175(k), for k >= 1." | Proved | [proofs/A376082.md](proofs/A376082.md) |
| [A401709](https://oeis.org/A401709) | "Apparently, A306682(n)\|a(n), for all n." | Proved | [proofs/A401709.md](proofs/A401709.md) |
| [A401850](https://oeis.org/A401850) | "Empirically, all terms are divisible by 8 (verified for n <= 250)." | Proved | [proofs/A401850.md](proofs/A401850.md) |
| [A380912](https://oeis.org/A380912) | "It appears that this triangle is made of the even rows of A089942." | Proved | [proofs/A380912.md](proofs/A380912.md) |
| [A230032](https://oeis.org/A230032) | "Is it true that 6 divides each term of the sequence?" | Disproved | [proofs/A230032.md](proofs/A230032.md) |
| [A401680](https://oeis.org/A401680) | "Replacing the condition a(k) < n-k <= 3*a(k) by 0 < n-k <= 2*a(k) gives A006949(n) for n >= 1 (checked for n <= 10^6; A006949 has offset 0 with a(0) = 1)." | Proved | [proofs/A401680.md](proofs/A401680.md) |
| [A340317](https://oeis.org/A340317) | "It looks like the n's, where a(n) is nonzero, are in A013929 and the n's, where a(n) = 0, are squarefree numbers (A005117)." | Proved | [proofs/A340317.md](proofs/A340317.md) |
| [A384488](https://oeis.org/A384488) | "Presumably, all odd terms are in A000466." | Proved | [proofs/A384488.md](proofs/A384488.md) |
| [A316312](https://oeis.org/A316312) | "Is it true that if k is a term then 100 * k is a term?" | Proved | [proofs/A316312.md](proofs/A316312.md) |
| [A385008](https://oeis.org/A385008) | "Terms <= 2500000 are 2, 3 or 4 (mod 6). Are there any terms from a different residue class?" | Disproved | [proofs/A385008.md](proofs/A385008.md) |
| [A386245](https://oeis.org/A386245) | "Is this sequence disjoint from A386246?" | Disproved | [proofs/A386245.md](proofs/A386245.md) |
| [A225065](https://oeis.org/A225065) | "It appears that 146 is the only term that can be generated by two values of n (7 and 9). There are no other duplicates in the first 10000 terms." | Proved | [proofs/A225065.md](proofs/A225065.md) |
| [A062400](https://oeis.org/A062400) | "It appears that the multiples of 16 and 25 are the only numbers for which a(n) = 0" | Proved | [proofs/A062400.md](proofs/A062400.md) |
| [A070797](https://oeis.org/A070797) | "It appears that the first differences of this sequence are always a multiple of 9." | Proved | [proofs/A070797.md](proofs/A070797.md) |
| [A145265](https://oeis.org/A145265) | "Does this sequence contain all of those and only those, positive integers that are congruent to 0, 1, 4, 5, 8, 15 (mod 18)?" | Proved | [proofs/A145265.md](proofs/A145265.md) |
| [A236532](https://oeis.org/A236532) | "It appears that the least m such that T(m, n) = n-1 is given by A103505(n) for n>= 1." | Proved | [proofs/A236532.md](proofs/A236532.md) |
| [A303548](https://oeis.org/A303548) | "Apparently, a(2 * n) = 2 * a(n)." | Proved | [proofs/A303548.md](proofs/A303548.md) |
| [A328567](https://oeis.org/A328567) | "Apparently, a(n)/n = 2^(1+A070940(n)) - 1." | Proved | [proofs/A328567.md](proofs/A328567.md) |
| [A329885](https://oeis.org/A329885) | "This differs from A051903 at n = 2, 4, 8, 12, 16, 24, 48, 80, 240. Are there any other such n?" | Proved | [proofs/A329885.md](proofs/A329885.md) |
| [A332011](https://oeis.org/A332011) | "Apparently, a(n) = 0 iff n = 0 or n belongs to A112714." | Proved | [proofs/A332011.md](proofs/A332011.md) |
| [A337385](https://oeis.org/A337385) | "Apparently, all terms are divisible by 255255 = 3*5*7*11*13*17." | Disproved | [proofs/A337385.md](proofs/A337385.md) |
| [A341691](https://oeis.org/A341691) | "Apparently, a(n) = n - a(n - A006519(n))." | Proved | [proofs/A341691.md](proofs/A341691.md) |
| [A343752](https://oeis.org/A343752) | "Apparently, a(n) = n iff n belongs to A000217." | Proved | [proofs/A343752.md](proofs/A343752.md) |
| [A365661](https://oeis.org/A365661) | "Are there only two zeros in the whole triangle?" | Proved | [proofs/A365661.md](proofs/A365661.md) |
| [A365849](https://oeis.org/A365849) | "Apparently, a(n) == 1 (mod 36) for n >= 2." | Proved | [proofs/A365849.md](proofs/A365849.md) |
| [A372438](https://oeis.org/A372438) | "Are there any squarefree terms > 6?" | Proved | [proofs/A372438.md](proofs/A372438.md) |
| [A372966](https://oeis.org/A372966) | "Apparently, a(n) == 1 (mod 240)." | Proved | [proofs/A372966.md](proofs/A372966.md) |
| [A374318](https://oeis.org/A374318) | "Apparently, the sequence only contains 0's, 1's and 2's. Empirically, a(n) = 1 iff n belongs to A042963." | Proved | [proofs/A374318.md](proofs/A374318.md) |
| [A381079](https://oeis.org/A381079) | "Are there only 4 zeros?" | Proved | [proofs/A381079.md](proofs/A381079.md) |
| [A381699](https://oeis.org/A381699) | "Question: if n is even, but not a multiple of 10, is there always a multiple k*n for which the last digit is the only even digit?" | Proved | [proofs/A381699.md](proofs/A381699.md) |
| [A384337](https://oeis.org/A384337) | "Are there any terms divisible by 4?" | Proved | [proofs/A384337.md](proofs/A384337.md) |
| [A394710](https://oeis.org/A394710) | "12 seems to be the only number, for which the sum of d(divisors of n), number of divisors, is equal to the number itself." | Proved | [proofs/A394710.md](proofs/A394710.md) |

Each proof document gives the argument in ordinary mathematical language, then explains how
the Lean files state and prove it.

## Checking the proofs yourself

You need [Lean 4](https://lean-lang.org/install/) (elan). Then run, in this folder:

```sh
lake exe cache get        # download the prebuilt Mathlib (several GB)
lake build                # check every proof
lake env lean Verify.lean # restate each claim and list the axioms it uses
```

`lake build` must finish without errors. `Verify.lean` restates each claim exactly as defined in
its `Statement.lean` file and prints the axioms each proof uses. The only axioms should be
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There
must be no `sorryAx`, which would mark an unfinished proof. The project uses Lean
`v4.38.0-rc2` and Mathlib `v4.38.0-rc2`.

## Layout

For each sequence, `MathsFactory/OeisA<number>/` contains the following files. (The Lean
namespace `MathsFactory` comes from the research setup the proofs were made in.)

- `Statement.lean` defines the sequence and the claim `Claim` directly from the OEIS wording.
  It also contains small `example`s that check the definitions against the first terms in the
  entry. Read this file to confirm that the formal claim says what the OEIS entry says.
- `Proof.lean` contains `theorem proof : Claim`, sometimes with helper lemmas in a separate file.
- For A387911, `ClaudeCount.lean` contains a second proof of the same claim, written
  independently.

## How these proofs were made

The proofs were found with AI assistance, using OpenAI GPT-6.3 Astra and Anthropic Claude
Opus 5.5 models in [Maths Factory](https://github.com/yigitefeoktar/maths-factory), a shared
research setup that targets little-known open problems. Each formal statement was written by a
model from one company and checked against the OEIS entry by a model from the other, before any
proof was accepted. A result counts as settled only because
Lean checks every step of the proof.

Maintained by Yigit Efe Oktar. Results added December 2026.

## License and citation

The Lean files and documents are released under the [Apache License 2.0](LICENSE), the same
license as Mathlib. To refer to these results, use the citation details in
[`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button shows them). Every
release is archived on Zenodo: [doi:10.5281/zenodo.25685013](https://doi.org/10.5281/zenodo.25685013)
always points to the latest version.
