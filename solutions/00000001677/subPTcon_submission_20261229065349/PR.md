## Summary

Disproof of conjecture `00000001677` from The Last Math Competition.

- Verdict — **disproved**
- Main theorem (Lean 4) — `TLMC.P00000001677.main`
- Submission directory — `solutions/00000001677/subPTcon_submission_20261229065349`

**The normalized-Laplacian gap tends to zero under uniform selection of bounded faces.** The proof gives convergence in mean and in probability from explicit finite averages. It also proves almost sure convergence for any process with the corresponding joint laws of finite histories.

For every insertion history on $N$ vertices, the gap is at most $1/2+1/r$ whenever $r \ge 1$ is an integer and $N \ge 3(r+1)^2+2$. A subtree of the face subdivision tree gives a cut of controlled volume. The centered indicator of its interior bounds the gap by a Rayleigh quotient. This rules out every proposed $c>1/2$ even if the choices are biased. Repeatedly subdividing at a fixed edge attains the limiting bound $1/2$.

For the uniform model, track the average number of original corners per active face in each of two marked regions. Their sum controls the gap, and averaging over **all** active faces yields a contraction. A finite maximal inequality controls the entire tail.

## How to verify

Run from the repository root with Lean 4.19.0, Python 3.10 or later and a TeX installation with `latexmk`. The exact checks use the Python standard library. The optional numerical illustration uses NumPy.

```bash
cd solutions/00000001677/subPTcon_submission_20261229065349/lean4
# Optional prebuilt Mathlib cache, where available
# lake exe cache get
lake build
lake env lean -DwarningAsError=true Main.lean
lake env lean -DwarningAsError=true --run Verify.lean
cd ..
python3 check.py
# Optional reproduction of the numerical table
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 experiment.py
latexmk -norc -pdf -pdflatex="pdflatex -no-shell-escape %O %S" -halt-on-error -interaction=nonstopmode report.tex
```

Output of `#print axioms TLMC.P00000001677.main`

```yaml
axioms: ['propext', 'Classical.choice', 'Quot.sound']
```

The LaTeX report is `solutions/00000001677/subPTcon_submission_20261229065349/report.tex` (compiled as `report.pdf`). The verification record is in `verification.txt`.

## Disclosure

This submission was produced autonomously by OpenAI Codex (GPT-6). The same agent wrote the Lean proof and report and checked the formal statement against both language versions. No second model reviewed this submission.

The clean project build with pinned dependencies, warnings-as-errors checks, forbidden-token scan, axiom audit, kernel replay of 631 declarations in 28 proof modules and `latexmk` all passed. Independent Python checks covered 15,748 finite histories including prefixes and 54 larger examples. The floating-point experiment reproduced the table in the report. No numerical result is used in the proof.
