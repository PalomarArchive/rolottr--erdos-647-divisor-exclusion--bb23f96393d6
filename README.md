# Contiguous Divisor Exclusion on $(10^{23}, 1.04 \times 10^{23}]$ and Lean 4 Barrier Framework for Erdős Problem #647

**Version 0.2.0.** [Erdős Problem #647](https://www.erdosproblems.com/647) remains **open**. This repository does **not** prove or disprove the full conjecture, and it does **not** re-verify prior exclusions on $(24, 10^{23}]$. Instead, it contributes two strictly separated verified results on the contiguous interval $(10^{23}, 1.04 \times 10^{23}]$ ($4 \times 10^{21}$ integers immediately past the $10^{23}$ computational frontier):

1. **Lean 4 kernel-verified (`Barrier.lean`, `Ends.lean`):**
   - The exact shift reformulation (`Barrier.shifts`), the small-divisor lower bound $2\tau(d) \le \tau(m)$ for $d \mid m$ and $d^2 < m$ (`Barrier.lower`), and the divisor exclusion criterion (`Barrier.reject`).
   - Non-vacuity boundary checks `Good 24` (`Barrier.boundary`) and `¬Good 25` (`Barrier.next`).
   - The modular wheel divisibility theorem: every integer $n > 100{,}000$ satisfying `Good n` is divisible by $W = 360{,}360$ (`Barrier.wheel`).
   - The interval reduction (`Barrier.interval`) and exact transfer equivalence (`Barrier.transfer`) matching `Erdos647.erdos_647` verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/647.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`.
   - Kernel-checked exclusions (`by decide +kernel`) for both $10^9$-wide endpoint intervals: $(10^{23}, 10^{23} + 10^9]$ (`Barrier.leftEnd`) and $(1.04 \times 10^{23} - 10^9, 1.04 \times 10^{23}]$ (`Barrier.rightEnd`).
2. **Dual-C++20 computationally verified outside the Lean kernel (`search.cpp`, `check.cpp`, `certificate.txt`, `tests.py`):**
   - Two independent C++20 implementations exhaustively exclude all $4 \times 10^{21}$ integers in $(10^{23}, 1.04 \times 10^{23}]$ using only the divisor exclusion criterion proven in `Barrier.reject`.
   - Across all $473{,}650$ surviving residue classes modulo $M = 57{,}761{,}421{,}157{,}440$ ($32{,}800{,}439{,}498{,}117$ candidate multiples of $M$ in the interval and $38{,}417{,}457$ post-single-prime-sieve positions), every position is excluded either by an explicit multi-prime divisor product or by one of the $79{,}816$ explicit fallback certificates `(n, k, d)` stored in `certificate.txt`, leaving **zero** unresolved integers.

The interval claim $(10^{23}, 1.04 \times 10^{23}]$ stands on its own without any assumption on $n \le 10^{23}$. Connecting it continuously down to $n = 24$ depends externally on prior computational exclusions up to $10^{23}$ (in particular Tomimizu Sota's exclusion of $(1.25 \times 10^{22}, 10^{23}]$ and Cairn Commons claim C-150 up to $1.25 \times 10^{22}$), which are not re-verified in this repository.

**Author:** Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr))  
**Upstream statement:** `Erdos647.erdos_647` in [`FormalConjectures/ErdosProblems/647.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/647.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (verbatim copy in `upstream/647.lean.txt`, SHA-256 `d39e7cc3d295dffd4eac95ce8c230ee0e7a6c22e0d6348343ee4233505752723`).  
**Prior work note (checked 20 December 2026):** Prior public computational exclusions reach $1.25 \times 10^{22}$ (Cairn Commons C-150 / Juan Sebastián Ruiz Hortal, Dec 2026) and $10^{23}$ (Tomimizu Sota, Dec 2026), and prior Lean 4 kernel-checked work certifies exclusions up to $10^8$/$10^9$ (Mian & Siddique, Aug–Sep 2026) and structural conditions such as $360 \mid n$ and Cunningham prime-quadruple restrictions (Shultsev, Dec 2026); see **Prior work** below. No earlier public exclusion of $(10^{23}, 1.04 \times 10^{23}]$ or full resolution of Erdős Problem #647 was found on 20 December 2026 in the sources checked.

## The problem

Let $\tau(m) = \sigma_0(m)$ count the positive divisors of a positive integer $m$ (with $\tau(0) = 0$). [Erdős Problem #647](https://www.erdosproblems.com/647) (Erdős–Selfridge, OEIS [A062249](https://oeis.org/A062249), [A087280](https://oeis.org/A087280), [A400986](https://oeis.org/A400986)) asks whether there exists an integer $n > 24$ such that
$$\max_{m < n}\big(m + \tau(m)\big) \le n + 2.$$
Equality holds at $n = 24$ (attained at $m = 20$ and $m = 22$, giving $26 = 24 + 2$), while $n = 25$ fails because $24 + \tau(24) = 32 > 27$.

In [`FormalConjectures/ErdosProblems/647.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/647.lean), this question is formalized as:

```lean
theorem erdos_647 : ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2 := by
  sorry
```

## What is Lean 4 kernel-verified

Both local modules (`Barrier` and `Ends`) and the registry module `Solution` compile with Lean `v4.37.0` and Mathlib `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`), are replayed by `leanchecker`, and are audited out-of-band by `audit/lean_gate.py` + `audit/lean/GateAudit.lean` across all 14 public theorems with **zero `sorry`** and **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound` — no `native_decide`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`). Every Lean file starts with `module` and uses Lean's module system; the public API of `Barrier.lean` is its ten declarations (the `step*` lemmas stay private), and `Ends.lean` exports `leftEnd_thm` and `rightEnd_thm`.

The four headline theorems are declared in `Solution.lean` under their public names and are stated, with `sorry`, in `Challenge.lean` (see [Registry submission](#registry-submission-palomar)). Each is the corresponding theorem of the project: `wheel_thm` and `transfer_thm` in `Barrier.lean`, `leftEnd_thm` and `rightEnd_thm` in `Ends.lean`.

| Declaration | Declared in | Proof | Summary |
|---|---|---|---|
| `Barrier.shifts` | `Barrier.lean` | — | For $n > 0$, `Good n ↔ ∀ k, 1 ≤ k → k < n → σ 0 (n - k) ≤ k + 2`. |
| `Barrier.lower` | `Barrier.lean` | — | If $d \mid m$ and $d^2 < m$, then $2 \cdot d.\mathrm{divisors.card} \le \sigma_0(m)$ (no coprimality needed). |
| `Barrier.reject` | `Barrier.lean` | — | If $0 < k$, $d \mid n - k$, $d^2 < n - k$, and $k + 3 \le 2\tau(d)$, then `¬Good n`. |
| `Barrier.boundary` | `Barrier.lean` | — | Non-vacuity control: `Good 24`. |
| `Barrier.next` | `Barrier.lean` | — | Non-vacuity control: `¬Good 25`. |
| `Barrier.wheel` | `Solution.lean` | `wheel_thm` (`Barrier.lean`) | For every $n > 100{,}000$, `Good n → 360360 ∣ n`. |
| `Barrier.interval` | `Barrier.lean` | — | For $lo \ge 100{,}000$, `Covered lo hi → ∀ n, lo < n → n ≤ hi → ¬Good n`. |
| `Barrier.transfer` | `Solution.lean` | `transfer_thm` (`Barrier.lean`) | Exact equivalence matching `Erdos647.erdos_647` on the LHS: given `Covered (10^23) hi` and `10^23 ≤ hi`, `(∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔ (∃ n > 24, n ≤ 10^23 ∧ Good n) ∨ ∃ n > hi, Good n`. |
| `Barrier.leftEnd` | `Solution.lean` | `leftEnd_thm` (`Ends.lean`) | Unconditional kernel-checked exclusion of $(10^{23}, 10^{23} + 10^9]$ (`by decide +kernel`). |
| `Barrier.rightEnd` | `Solution.lean` | `rightEnd_thm` (`Ends.lean`) | Unconditional kernel-checked exclusion of $(1.04 \times 10^{23} - 10^9, 1.04 \times 10^{23}]$ (`by decide +kernel`). |

`Ends.lean` is deterministically generated from `Ends.base` by `gen_ends.py`, which is untrusted certificate generation: soundness depends only on the Lean kernel evaluating `from_series`, `series_sound`, `block_sound`, and `unpack_sound` via `by decide +kernel`.

## What is dual-C++20 verified outside the Lean kernel

No Lean theorem executes the full $(10^{23}, 1.04 \times 10^{23}]$ scan. Instead, `Proof.md` documents the exact mathematical reduction, residue partition, sieve arithmetic, and 128-bit/64-bit integer overflow bounds, and two independent C++20 programs verify the entire interval using only the `Barrier.reject` divisor criterion:

- **`search.cpp` (exhaustive producer):** lifts $W = 360{,}360$ in prime-factor order $(2, 2, 2, 3, 17, 19, 23, 29, 31)$ to $M = 57{,}761{,}421{,}157{,}440$, packs primes $43 \dots 251$ relative to $Q = 37 \cdot 41$ in byte-aligned little-endian bitmasks, runs the multi-prime tail pass over primes $37 \dots 1021$ for $k \le 120$, searches fallback divisor certificates up to $k \le 1200$ and $D = 3 \times 10^{11}$, and emits `certificate.txt`.
- **`check.cpp` (independent deterministic replay):** independently checks all $360{,}359$ nonzero residues mod $360{,}360$, lifts in a distinct prime order $(2, 3, 2, 2, 19, 17, 29, 23, 31)$ to $M$, packs primes $41, 47 \dots 239$ relative to $Q = 37 \cdot 43$ in 64-bit word tables, independently re-validates every multi-prime divisor certificate by trial division and direct remainder, pre-validates every explicit fallback certificate in `certificate.txt` against `low < n <= high`, `360360 | n`, `d^2 < n - k`, and `2 * tau(d) >= k + 3`, consumes each fallback certificate **exactly once**, and enforces exact agreement on all header totals.
- **`tests.py`:** runs independent Python divisor/shift/boundary checks for $n \le 4096$ and $1 \le n \le 1024$, verifies `certificate.txt` structure, and runs 10 negative/malformed-certificate tests against the compiled `check` binary (endpoint tampering, row omission, duplicate rows, extra rows, and corrupted fields).

### Scan summary (`certificate.txt` header)

| Quantity | Value |
|---|---:|
| Interval $(L, H]$ | $(10^{23},\; 1.04 \times 10^{23}]$ ($4 \times 10^{21}$ integers) |
| Lifted modulus $M$ | $57{,}761{,}421{,}157{,}440$ |
| Surviving residue classes mod $M$ | $473{,}650$ |
| Total candidate positions in $(L, H]$ | $32{,}800{,}439{,}498{,}117$ |
| Survivors after single-prime filters ($37 \dots 1021$) | $38{,}417{,}457$ |
| Sum of $n - L$ over post-sieve survivors | $76{,}835{,}659{,}472{,}682{,}020{,}741{,}367{,}785{,}040$ |
| Explicit fallback certificates in `certificate.txt` | $79{,}816$ |
| Unresolved integers in $(10^{23}, 1.04 \times 10^{23}]$ | **$0$** |

**Trusted base for the full-interval exclusion:** the mathematical exhaustiveness argument in `Proof.md`, both C++20 implementations (`search.cpp`, `check.cpp`), the GNU C++20 compiler and standard library, and the 64-bit little-endian Linux hardware that executed the binaries.

## Evidence

| Component | Checked by | Settles |
|---|---|---|
| `Barrier.shifts`, `Barrier.lower`, `Barrier.reject`, `Barrier.boundary`, `Barrier.next`, `Barrier.interval`, `Barrier.wheel_thm`, `Barrier.transfer_thm` (`Barrier.lean`) | Lean 4 kernel (`lake build` + `leanchecker` + `audit/lean_gate.py`) | Exact structural lemmas and upstream transfer matching `Erdos647.erdos_647` verbatim at `ecc6eb8f` |
| `Barrier.leftEnd_thm`, `Barrier.rightEnd_thm` (`Ends.lean`) | Lean 4 kernel (`by decide +kernel` + `leanchecker` + `audit/lean_gate.py`) | Unconditional exclusion of $(10^{23}, 10^{23} + 10^9]$ and $(1.04 \times 10^{23} - 10^9, 1.04 \times 10^{23}]$ |
| `Barrier.wheel`, `Barrier.transfer`, `Barrier.leftEnd`, `Barrier.rightEnd` (`Solution.lean`) | Lean 4 kernel + Palomar's Comparator (statement identity with `Challenge.lean`) | The four headline theorems under their public names, with exactly the `Challenge.lean` statements |
| Full interval $(10^{23}, 1.04 \times 10^{23}]$ | Dual independent C++20 (`search.cpp`, `check.cpp`) + `certificate.txt` + `tests.py` | Computational exclusion of all $4 \times 10^{21}$ integers in $(10^{23}, 1.04 \times 10^{23}]$ |

## What is not claimed

- **Erdős Problem #647 remains open:** this repository neither proves nor disproves `Erdos647.erdos_647`.
- **No verification of $(24, 10^{23}]$:** connecting $(10^{23}, 1.04 \times 10^{23}]$ continuously down to $24$ depends externally on prior computational bounds up to $10^{23}$, which are not re-checked here.
- **No kernel execution of the interior scan:** `Barrier.transfer` leaves `Covered (10^23) hi` as an explicit Lean hypothesis; only the two $10^9$-wide endpoint intervals are checked inside the Lean kernel (`Ends.lean`), while the full $4 \times 10^{21}$-wide interval is verified by the dual C++20 programs.

## Prior work

Checked on **20 December 2026** across `teorth/erdosproblems`, `erdosproblemaday.com`, `google-deepmind/formal-conjectures`, GitHub, the Palomar registry, arXiv, and Zenodo (not an exhaustive literature search; prior works are summarized neutrally in their own terms):

- **Tomimizu Sota** ([`Sota000-1/erdos-problem-647`](https://github.com/Sota000-1/erdos-problem-647), Zenodo [DOI 10.5281/zenodo.25420356](https://doi.org/10.5281/zenodo.25420356) / [record 25436154](https://zenodo.org/records/25436154), Dec 2026): reports a CPU and CUDA computational exclusion of $(1.25 \times 10^{22}, 10^{23}]$, extending the prior C-150 bound to $10^{23}$. Our interval $(10^{23}, 1.04 \times 10^{23}]$ starts immediately above this $10^{23}$ endpoint.
- **Juan Sebastián Ruiz Hortal** ([Zenodo record 25162642](https://zenodo.org/records/25162642), [`JuanRuizHortal/erdos-647-computational`](https://github.com/JuanRuizHortal/erdos-647-computational), Cairn Commons claim C-150, Dec 2026): reports a reproducible computational exclusion of $24 < n \le 1.25 \times 10^{22}$ using arithmetic reductions, two enumerations, and individually checkable witnesses, along with survey and partial results ([Zenodo 25426990](https://zenodo.org/records/25426990), Dec 2026).
- **Velj Janoski** ([`veljjanoski/erdos647`](https://github.com/veljjanoski/erdos647), Sep 2026): GPU search reporting no solution with $24 < n \le 10^{22}$.
- **Scott D. Hughes** ([`scottdhughes/erdos647-proof-chain`](https://github.com/scottdhughes/erdos647-proof-chain), Jul 2026) and related modular reduction searches: computational exclusions reaching $\approx 9.17 \times 10^{18}$, and earlier searches such as `salw2e/erdos-647` ($10^{12}$) and Jonathan Agustin ([Zenodo 25123466](https://zenodo.org/records/25123466), Dec 2026, $10^{16}$ with six necessary primality conditions).
- **Ibrahim Mian & Shayaan Siddique** ([arXiv:2608.17880](https://arxiv.org/abs/2608.17880), Palomar `PALOMAR-2026-09-04-000003`, Aug–Sep 2026): Lean 4 kernel-checked exclusion certificates for Erdős Problem #647 up to $10^8$ / $10^9$.
- **Dmitriy Shultsev** (Palomar `PALOMAR-2026-12-18-000131`, Dec 2026): Lean 4 formalization proving $360 \mid n$ and simultaneous Cunningham prime-quadruple conditions for any $n > 24$ satisfying the problem inequality.
- **Other 2026 preprints:** statistical/density analyses of divisor surplus (Zenodo records `24650835`, `24701872`, `24765928`), finite congruence cover studies (`25238145`, `25238234`), and an April 2026 AI-assisted preprint (`19799776`); the problem remains open in the catalogues and databases checked.

## How to verify

### Fast verification (Lean 4 gate + `Ends.lean` regeneration + C++ compile, self-test, and `tests.py`)

This is the exact check run by GitHub Actions CI:

```sh
bash verify.sh
```

`verify.sh` verifies `SHA256SUMS`, checks that the left-hand side of `Barrier.transfer` matches `upstream/647.lean.txt` verbatim in `Barrier.lean`, `Challenge.lean` and `Solution.lean`, checks that the four statements are identical in `Challenge.lean` and `Solution.lean`, regenerates `Ends.lean` from `gen_ends.py` and compares byte-for-byte, compiles both `check.cpp` and `search.cpp` with GNU C++20, runs `./check --self-test` and `python3 -B tests.py`, elaborates `Challenge.lean` and requires exactly its four deliberate `sorry` warnings and nothing else, and runs `audit/lean_gate.py` (`lake build` of `Barrier`, `Ends` and `Solution`, `leanchecker` replay of all three, and the out-of-band axiom audit across all 14 public theorems).

### Registry submission (Palomar)

The repository carries the files the [Palomar registry](https://submit.palomar-registry.org) requires:

| File | Content |
|---|---|
| `Challenge.lean` | The two definitions `Barrier.Good` and `Barrier.Covered` (copied word for word from `Barrier.lean`, so the file depends on Mathlib only) and the four headline statements `Barrier.wheel`, `Barrier.transfer`, `Barrier.leftEnd`, `Barrier.rightEnd`, each with a deliberate `sorry` |
| `Solution.lean` | Proofs of the four Challenge theorems from `Barrier.lean` and `Ends.lean` (no `sorry`, `admit` or `native_decide`; standard axioms only) |
| `comparator.json` | Comparator configuration: modules `Challenge` and `Solution`, the four theorem names, permitted axioms `propext`, `Quot.sound`, `Classical.choice` |
| `formalization.yaml` | Registry metadata (formalization.yaml v0.4) |
| `.github/workflows/palomar-preflight.yml` | Palomar's mechanical preflight (the registry's reusable `submission.yml` at a pinned commit), run on every push to `main` and by hand |

The compared theorems are partial results: Erdős Problem #647 stays open, `Barrier.transfer` keeps the coverage of the interior as an explicit hypothesis, and only the two $10^9$-wide endpoint intervals are checked inside the Lean kernel. The preflight is advisory: it does not run editorial review or registration.

### Full deterministic C++20 replay of $(10^{23}, 1.04 \times 10^{23}]$

On a 64-bit little-endian Linux host with GNU C++20 and `unsigned __int128`, run the full deterministic replay of `certificate.txt` across all $473{,}650$ classes and $32{,}800{,}439{,}498{,}117$ positions:

```sh
g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 check.cpp -o check
./check --self-test
python3 -B tests.py ./check
./check certificate.txt
```

Or pass `--full-replay` to `verify.sh` to run the full C++ replay as part of the verification script:

```sh
bash verify.sh --full-replay
```

### Independent regeneration of `certificate.txt` from scratch

To independently regenerate `certificate.txt` without reading any input table and compare byte-for-byte:

```sh
g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 search.cpp -o search
./search 4000000000000000000000 extra.txt > rows.log
tail -n 1 rows.log > rebuilt.txt
cat extra.txt >> rebuilt.txt
cmp certificate.txt rebuilt.txt
```

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` (Palomar's supported toolchain floor is `v4.35.0-rc2`), and to Lean's module system: every Lean file starts with `module`, `Barrier.lean` exports its public API with `public import` and `@[expose] public section`, and `Ends.lean` exports `leftEnd_thm` and `rightEnd_thm`. The certificate data of `Ends.lean` is byte-identical to 0.1.0; only its header and the two theorem lines changed.
- Added `Challenge.lean`, `Solution.lean`, `comparator.json`, a root `formalization.yaml` and the Palomar preflight workflow. The four headline theorems keep their public names `Barrier.wheel`, `Barrier.transfer`, `Barrier.leftEnd`, `Barrier.rightEnd`, now declared in `Solution.lean`; their proofs are `wheel_thm`, `transfer_thm` (`Barrier.lean`) and `leftEnd_thm`, `rightEnd_thm` (`Ends.lean`), with the same statements as before.
- `verify.sh` additionally checks the statement identity between `Challenge.lean` and `Solution.lean`, elaborates `Challenge.lean` (exactly four `sorry` warnings), and runs the gate on `Solution` as well (14 public theorems).
- Corrected the author metadata to Nicolas Fernando Martini (the 0.1.0 files carried a wrong name).

The mathematics, the C++20 programs, the certificates and the informal note `Proof.md` are unchanged.

## License

Copyright 2026 Nicolas Fernando Martini. Original code, certificates, verification scripts, and Lean 4 proofs are licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
