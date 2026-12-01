# Changelog

## 1.3.1

- The title page now reads "Version 1.3.1." (version 1.3.0 still showed "Version 1.2.0, 2026-11-26."), the citation in the README names the current version and the version DOI of 1.3.0, and the 1.3.0 heading below carries its release date.
- T5' now has a written proof (Section 5), from T3, the definitions, the cover of C7 with Lemmas wb and wb2, and T4'.
- The printed C7 and C8 extremes are rounded outward, so each printed value is a valid bound. The certificate records are unchanged.
- The C7 run date in Appendix B now matches its run record (2026-11-30).
- Writing fixes: notation defined where it is used, and references for Lean 4 [19] and mathlib [20].
- The C5 cross-check record is regenerated; only its name string changed ("Gamma=100000"), and its numbers are unchanged. No theorem statement or certificate result changes.

## 1.3.0 (2026-11-30)

- Certified upper bound lowered from 593 to 592: every run of c_n has length at most 592 under RH (T4'), and the torus bracket is 589 to 592 (T5'). New Lemma wb2: a cover that conditions on the phases of the first two zeros, checked in ball arithmetic by certificate C7 and in exact rational arithmetic by certificate C8 (code and records in `code/`, `code/c7c8-593-v2/`).
- T4 and T5 (593) stay in the paper; T4' and T5' supersede them as the upper bound.
- Lean scope is unchanged: Lean covers T7 and T4 (593), not T4'.
- Figure 3 and the Remarks are updated to the bracket 589 to 592.
- The two private working files `lean/REVIEW-r1.md` and `lean/STATE.md` no longer ship; the release manifest lists the shipped `lean/` files one by one.

## 1.2.0 (2026-11-26)

- New section "Formal verification" and one sentence in the abstract: Lean 4 certificates in `lean/`. T7 (no window of 534, K = 2000) is checked by the Lean kernel with the standard axioms only. T4 (no run of 594 of one sign) is checked by the kernel plus 40 `native_decide` axioms, under two hypotheses taken as input: each zero lies in its certified interval, and the displayed tail bound holds. The Riemann hypothesis is not removed.
- The paper's mathematical content, certificates and numbers are unchanged.
- Version DOI of 1.2.0: to be assigned by Zenodo; the concept DOI 10.5281/zenodo.24517615 is unchanged.

## 1.0.2 (2026-11-24)

- Use of AI statement updated.

## 1.0.1

- DOI added.

## 1.0

- First release.
