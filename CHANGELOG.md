# Changelog

## 1.4 (2026-12-20)

- Added canonical Page-1 author ORCID, Keywords, and Version/DOI front matter.
- Refined the abstract, added reference [22] (exact torus run length 590), tightened the Alpöge remark, and removed outline and open-question telegraphing.
- Added Pandoc captions to all seven tables, inserted prose bridges around Figures 1 to 3, standardized the Concluding remarks heading, updated author formatting in [15], removed a local home-directory path from `lean/README.md`, and rebuilt the PDF.
- No theorem, proof, constant, or certificate value changes.

## 1.3.2 (2026-12-02)

- The remark on Alpöge's proof of RH (Section 1, and its note in the Remarks section) now says that, according to [13], RH is machine-checked in Lean but not yet refereed, so T1 to T5, T4' and T5' hold without assuming RH, subject to Alpöge's proof. T6 and the two-sided readings still need LI_theta.
- Reference [12] gives the note's length as 4 pages (page count corrected from 5); references [12] and [13] were accessed again on 1 December 2026. No theorem statement or certificate result changes.

- Two sentences corrected after an outside reading: the results table now gives T2's hypotheses as the theorem states them (the model of Section 2, which uses RH to define $F$), not "none beyond the model"; Appendix C now lists all trusted inputs of the Lean T4 and T7 proofs, adding the containment of the paper's zero intervals in the Lean boxes (checked by a Python `assert`, not in Lean) and the identity of `thetaOf` with $2\arctan(1/(2\gamma_k))$ (stated, not proved in Lean); lean/README.md says the same. No theorem or certificate changes.

- The remark on Alpöge's proof now says that a written proof following Alpöge's construction and claiming to be complete, not refereed, was posted on 27 November 2026 (new reference [21], arXiv:2611.38136), which we have not checked; the as-of date is 2 December 2026.

- The abstract points to Appendix C for the inputs trusted outside Lean. The README citation names the version DOI of 1.3.1.

- The abstract names the corrections; a new last section, Version history, gives them and lists the earlier versions.

- Code fix: The certificate scripts for C2 and C7 ran only with the fork start method of Python multiprocessing; they now run under any start method, with identical results.
- The certificates C1 to C4, C7 and C8 were rerun on 2 December 2026 with the start-method fix; all results are identical. C5 and C6 were not rerun.
- Run times and memory figures in the main text now equal the run records of 2 December 2026 (C6 keeps its record of 24 November 2026).
- Notation: gamma_E, T_used and OUT are defined at first use; the error term is epsilon(t) and the C3 phase is psi (the fractional part of the position of the first trough).
- Smaller corrections after a later reading, with no change to any theorem or certificate result: the heading of the paragraph on LI_theta(1400) alone names the C1 phases it is about; the README and the Zenodo description restate the abstract's conditions (RH, the trusted zero count, LI_theta, zeros up to 2*10^5, the Bellotti-Wong bound); two certified upper ends are rounded up (0.9410, 0.9063), the largest C2 rho is labelled as at most 0.99508 and the certified smallest C2 overlap is rounded down (0.01708); the density bound at Gamma = 2*10^5 reads 10^-1161087, as in its run record; the input of the second C2 failure is described as one zeroed weight; the sourcing sentence for [8], the pointers into [2] and [4], and references [6], [7], [11] and [15] are corrected or completed; the lead-in to the broken inputs says which inputs ship in code/broken/; the novelty sentence names [2] as the earlier work on these runs; a sentence says that the scripts and logs of the floating-point searches are not shipped.

## 1.3.1 (2026-12-01)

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

## 1.2.1 (2026-11-27)

- Author ORCID and affiliation added to the citation metadata.

## 1.2.0 (2026-11-26)

- New section "Formal verification" and one sentence in the abstract: Lean 4 certificates in `lean/`. T7 (no window of 534, K = 2000) is checked by the Lean kernel with the standard axioms only. T4 (no run of 594 of one sign) is checked by the kernel plus 40 `native_decide` axioms, under two hypotheses taken as input: each zero lies in its certified interval, and the displayed tail bound holds. The Riemann hypothesis is not removed.
- The paper's mathematical content, certificates and numbers are unchanged.
- Version DOI of 1.2.0: to be assigned by Zenodo; the concept DOI 10.5281/zenodo.24517615 is unchanged.

## 1.0.2 (2026-11-25)

- Use of AI statement updated.

## 1.0.1 (2026-11-25)

- DOI added.

## 1.0 (2026-11-24)

- First release.
