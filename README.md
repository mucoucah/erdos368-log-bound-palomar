# Erdős Problem 368: the largest prime factor of n(n+1) is at least c log n

Snapshot date: 2026-12-31 (CT).

Partial results for Erdős Problem 368. Lean 4 proofs that the largest prime factor F(n) of n(n+1) satisfies F(n) >= c log n for some c > 0 and all n >= 1, and the formal-conjectures variant erdos_368.variants.tendsto (F(n) tends to infinity, Pólya 1918). The conjectured bound F(n) >> (log n)^2 is not proved. The abc input is OpenAI's Lean formalization.

## Private note (default wording)

> Logarithmic lower bound (partial result) of Erdős Problem 368. AI-generated solutions are appearing fast and are scattered across many places; we are porting them and organizing them in a reputable registry. We are not claiming credit for the result, and full credit goes to the original authors (the proof is from the standard abc argument bounding the radical of n(n+1), with the abc theorem from openai/math; mucoucah ported it to Lean 4.35.0-rc2 and Mathlib).

## Credits

- OpenAI, openai/math @ 0a7d702: Lean proof of the abc theorem (Apache-2.0).
- Steven Kearney, steven-khimba/palomar936: Lean v4.35.0-rc2 port of the OpenAI abc sources (Apache-2.0).
- The Formal Conjectures Authors, google-deepmind/formal-conjectures @ 9097e2f: statements and definitions (Apache-2.0).

## Scope

A logarithmic lower bound for the largest prime factor of n(n+1), and F(n) -> infinity. Partial results only: the conjectured lower bound of order (log n)^2 in Erdős Problem 368 is not proved.
