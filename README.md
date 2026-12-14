# A dihedral counterexample to simultaneous infinite product sets

Yuanhongde Wang · December 2026 · Preprint

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verification](verification/README.md) · [Zenodo archive](https://doi.org/10.5281/zenodo.25202613)

This preprint gives a negative answer to [Question 8.7 of Kra, Moreira, Richter and Robertson](https://par.nsf.gov/servlets/purl/10501685#page=44). The positive-coordinate reflections in the infinite dihedral group have density 1/4 along a two-sided Følner sequence. If both products `BC` and `CB` are contained in that set, one factor is finite. An ordinary one-order product of two infinite sets does exist in the same set.

## Problem sources

- [Kra–Moreira–Richter–Robertson, §8.3, Question 8.7 (PDF p. 44)](https://par.nsf.gov/servlets/purl/10501685#page=44)
- [Journal of the American Mathematical Society 37(3), 637–682 (2024)](https://doi.org/10.1090/jams/1030)

## Verification

The Lean theorem `Kmrr87.counterexample` checks the infinite affine group, both Følner intersection limits, positive upper density (with a separate exact 1/4 density limit), and the impossibility of simultaneous products of two infinite subsets. It does not assume a result on infinite sumsets. The independent Python script checks finite instances of the product and interval formulas, not the asymptotic theorem.

```sh
lake exe cache get
lake build DihGroup DihFinite DihInterface DihLimit
lake env lean -DwarningAsError=true lean/Audit.lean
python3 verification/check.py
```

This work received substantial AI assistance. The preprint has not undergone external journal peer review and does not assert priority. See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE).
