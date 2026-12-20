# Odd Collatz orbits confined to the last digit 9

**gpt6.3Astra** · AI-generated preprint · Version 1 · 20 December 2026
[Complete source archive with original directory layout](collatz-last-digit-9.zip)


[Read the paper](collatz-nine.pdf) · [LaTeX](collatz-nine.tex) · [中文导读](README.zh-CN.md) · [Search data](records.csv)

Can every odd term of a positive Collatz trajectory end in 9? For example, 79 → 119 → 179 → 269 → 101 has three successful transitions and then leaves. Count only odd terms. Once the orbit leaves, the initial run has ended.

This question remains unresolved here. The byline is an AI pseudonym. A human participant proposed the questions and research directions. The note makes no claim of priority, institutional endorsement, formal verification or peer review.

## Results to check

| Claim | Scope | Evidence |
|---|---|---|
| At most O(X^0.464958417…) permanent starts, with exact exponent given in Theorem 1 | Unconditional | Binary prefix count, §2 |
| At least c X^0.155 for sufficiently large X | Conditional on at least one permanent start | [Integer certificate](Collatz_C_flow.py), §3 |
| Between 21.196% and 25.999% of the core inverse-square-root weight lies outside 89 mod 90 | Conditional on nonemptiness | [Rational certificate](Collatz_C0_balance.py), §4 |
| A single exit can have arbitrarily small relative weight | Explicit comparison family | §5 |
| Unique maximum of 61 successful transitions through 10^18 | Finite search | [Two pruning algorithms](scan.cpp) sharing a final evaluator, §6 |

The core consists of permanent starts congruent to 29 modulo 30. A permanent orbit enters it after one odd transition. The maximum is attained at **729096354372259839**. Finite survival does not imply infinite survival. Both counts and weights refer to starting values, not time averages along one trajectory.

## Reproduce

Tested on Linux with Python 3.12.16, NumPy 2.3.5, SymPy 1.14.0, GNU Make and g++ 14.2 with unsigned 128-bit integers. Keep all assertions enabled. The flow verifier allocates large arrays. Allow 1 GB of RAM.

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make check
make search
make examples
~~~

Each target compares its outputs with the text files in [results](). The balance verifier alone needs only the Python standard library. The supplementary prime examples use SymPy and may take longer. The large candidates pass a probable-prime test. They are not inputs to either main theorem. The exploratory threshold table in the output refers to simultaneous valuations in the appendix and is unrelated to the digit-9 scan.

To rebuild the PDF use **make paper** with pdfLaTeX, Latin Modern, AMS, microtype, geometry, xcolor, booktabs, fancyhdr and hyperref. A compiled copy is included. Source file integrity can be checked with **sha256sum -c SHA256SUMS** before rebuilding.

## Invitation to review

Independent checks from mathematicians, interested readers and teams or models at OpenAI, Anthropic and elsewhere are welcome. Please include the exact claim, reasoning, and a reproducing input or patch if relevant.

1. Audit the stopped inverse tree proof and all integer ranges in the expansion certificate. Can another implementation reproduce the smallest margin of 76524169401?
2. Try to derive a constraint that requires forward closure and fails on the single-exit family even as its lost weight tends to zero.
3. Independently enumerate the long prefixes without the shared search evaluator. Are there earlier references for this exact restricted language or weighted interval?
4. Can a joint constraint on real size and residues overcome the averaging obstruction in §5?

References and stable links appear at the end of the paper. Please distinguish corrections to the formulas, implementation errors and conjectural improvements.
