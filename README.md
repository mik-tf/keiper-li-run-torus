# The longest sign run of Keiper-Li second differences: a torus problem and its dual

Author: Michaël Perreault (Independent researcher, ORCID https://orcid.org/0009-0003-0017-7658)

Version 1.4, 2026-12-20.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24517615.svg)](https://doi.org/10.5281/zenodo.24517615)

Let lambda_n be the Keiper-Li coefficients and c_n = lambda_(n+1) - 2 lambda_n + lambda_(n-1) their second differences. Assuming the Riemann hypothesis (RH), every run of one sign of c_n has length at most 592, improving the bound 621 of the [previous paper](https://github.com/mik-tf/keiper-li-sign-runs). The companion torus problem, where the phases of the cosines in the zero formula are free, has value between 589 and 592: the upper bound is conditional on RH, and the lower bound 589 is conditional on RH and on a trusted count of the first 1400 zeros. Under RH and the independence of pi and the zero angles over the rationals (hypothesis LI_theta), the torus value equals the longest run of c_n, so the bracket is two-sided for c_n only then. Under RH, the trusted zero count and LI_theta for the zeros up to height 2*10^5, runs of 589 values of each sign occur with positive lower density, using an explicit zero-counting bound of Bellotti and Wong. A duality theorem shows that a finite certificate exists exactly above the torus value. The upper bound 592 uses a cover that conditions on the phases of the first two zeros (Lemma wb2, certificates C7 and C8). Each result carries its hypotheses and its label (proved, certified, conditional or numerical) in the paper.

Paper: [the-longest-sign-run-of-keiper-li-second-differences-a-torus-problem-and-its-dual.pdf](the-longest-sign-run-of-keiper-li-second-differences-a-torus-problem-and-its-dual.pdf) (source: [paper.md](paper.md)). Appendix B of the paper lists every certificate and the command that reproduces it.

## Licences

- Text (`paper.md`, the PDF) and the archived certificates: CC BY 4.0, see [LICENSE-paper.md](LICENSE-paper.md).
- Code in `code/`: MIT, see [LICENSE](LICENSE).

## Rebuild the PDF

The paper was built from `paper.md` with mdtexpdf, a Markdown-to-LaTeX converter (pdfLaTeX). Rebuilding the PDF is optional; the certificate code in `code/` runs on its own.

## Re-run the certificates

Python 3.12 or later with python-flint 0.9.0 (Arb, 128-bit balls), numpy and mpmath (the last two only for the cross-check C5). Run from the directory `code/`; each command writes to `OUT`, never to the archived files. An archived file differs from a re-run only in timing and run-record fields.

```
cd code; mkdir -p OUT
python3 certify_torus584.py z2000.json inputs_c1_589.json OUT/cert_c1_torus589.json
python3 certify_c2.py z2000.json 594 vectors_c2.json OUT/cert_c2_L594.json --jobs 4
python3 certify_comb_rob.py z2000.json 534 6 sine 2000 robust OUT/cert_c3_K2000.json
python3 certify_comb_rob.py z2000.json 534 6 sine 1400 robust OUT/cert_c3_K1400.json
python3 certify_tail_c4.py z2000.json inputs_c1_589.json inputs_c4_200000.json OUT/cert_c4_589_G200000.json
python3 crosscheck_c5.py . --c1-inputs inputs_c1_589.json --c1-cert cert_c1_torus589.json --c4-cert cert_c4_589_G200000.json --json OUT/crosscheck_c5_589.json
python3 certify_c6.py z2000.json 594 vectors_c2.json OUT/cert_c6_L594.json --jobs 4
python3 certify_c7.py z2000.json c7c8-593-v2/in593.json OUT/c7_out.json --jobs 2
python3 certify_c8.py z2000.json c7c8-593-v2/in593_c8.json OUT/c8_out.json --jobs 2
```

C1 certifies Theorem T3 (window 589), C2 and C6 (an independent exact rational check) Theorem T4 (window 594), C7 and C8 (an independent exact rational check; inputs made by `make_inputs_c7.py`, archived in `code/c7c8-593-v2/`) Theorem T4' (window 593, runs of at most 592), C3 Theorem T7, C4 Theorem T6, and C5 is a floating point cross-check, not a certificate. Each takes from seconds to a few minutes; the exact timings, the inputs that must fail (`code/broken/`) and their logs (`code/runs/`) are listed in Appendix B. Figure data: `python3 make_figure_data.py` reads only archived files.

The two `code/cert_c4_*.json` records are reruns of the shipped `certify_tail_c4.py` and `nt_bound.py` (sha256 of `nt_bound.py`: 7f84dd6c2116139cd8f0a35f34a9fc32dec8e5ea9d077805544f743efa8a80c4) and carry their hashes. The seven older records `code/runs/res_c4_*.json` (runs of 24 November 2026) carry `script_sha256` 99bcb9f0 (the `certify_tail_c4.py` they ran) and `nt_bound_sha256` 0fb58a98 (prefixes). They ran `nt_bound.py` with sha256 cd410e33; their `nt_bound_sha256` field was later changed to 0fb58a98, as disclosed in 1.3.1. The shipped `nt_bound.py` (7f84dd6c) and `certify_tail_c4.py` (1d13a29d) differ from the versions the runs used only in comments and docstrings (identical syntax trees once docstrings are removed, checked with `ast.dump`).

## Cite as

Perreault, M. The longest sign run of Keiper-Li second differences: a torus problem and its dual, version 1.4. https://github.com/mik-tf/keiper-li-run-torus (DOI: [10.5281/zenodo.24517615](https://doi.org/10.5281/zenodo.24517615) (all versions; v1.0 is [10.5281/zenodo.24517616](https://doi.org/10.5281/zenodo.24517616); v1.3.0 is [10.5281/zenodo.24698182](https://doi.org/10.5281/zenodo.24698182); v1.3.1 is [10.5281/zenodo.24711427](https://doi.org/10.5281/zenodo.24711427))). See [CITATION.cff](CITATION.cff).
