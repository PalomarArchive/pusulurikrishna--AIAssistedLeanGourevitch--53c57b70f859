# Minimal Gourevitch $1/\pi^3$ Lean 4 Proof

This repository provides a **completely unconditional (zero-hypothesis) Lean 4 formal proof** of Boris Gourevitch's 2002 $1/\pi^3$ series, directly resolving the benchmark statement `gourevitch_series_identity` in Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/Gourevitch.lean`):

$$\sum_{n=0}^{\infty} \frac{1 + 14n + 76n^2 + 168n^3}{2^{20n}} \binom{2n}{n}^7 = \frac{32}{\pi^3}.$$

It is intentionally minimal—containing only the formal proof modules, toolchain pin, axiom audit, and single-command verification script—so maintainers and reviewers can verify the claim cleanly in minutes.

---

## Target Theorem (Zero Hypotheses)

In [`RamanujanPi/GourevitchUnconditional.lean`](./RamanujanPi/GourevitchUnconditional.lean):

```lean
theorem gourevitch_series_identity :
    ∑' n : ℕ, ((1 + 14 * n + 76 * n ^ 2 + 168 * n ^ 3) / (2 ^ (20 * n)) : ℝ) *
      Nat.centralBinom n ^ 7 = 32 / (Real.pi ^ 3) := by
```

There are **no hypotheses** before the colon `:`.

---

## One-Command Reviewer Verification

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib4 revision:** pinned in [`lake-manifest.json`](./lake-manifest.json) (`6ac5f8c0c080241a2bb1a2241cbb1d5a067e4cd7`)

From a fresh clone (typically ~2–4 minutes after downloading the Mathlib cache):

```bash
lake exe cache get
./scripts/verify_lean.sh
```

[`scripts/verify_lean.sh`](./scripts/verify_lean.sh) verifies three strict gates:
1. Zero `sorry`, `admit`, custom `axiom` declarations, or `native_decide` across `RamanujanPi/` and `GourevitchProof.lean`.
2. Clean `lake build GourevitchProof` compilation from scratch.
3. Kernel axiom inspection via [`RamanujanPi/AxiomAudit.lean`](./RamanujanPi/AxiomAudit.lean), confirming `gourevitch_series_identity` (and all 10 exported entries) depends strictly on:

```text
[propext, Classical.choice, Quot.sound]
```

Expected final output: `=== ALL LEAN GATES PASSED ===`.

### Palomar Comparator check

Requires `bwrap` (bubblewrap) and a toolchain bundling `leanexport`, `nanoda_bin`, and `con-ron`:

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

This compares `Solution.lean` against the `Challenge.lean` statement with the Lean, nanoda, and con-ron kernels, permitting only `[propext, Quot.sound, Classical.choice]`. Expected final output: `Your solution is okay!`.

---

## Repository Map

| Path | Lines | Declarations | Role |
|---|---:|---:|---|
| `RamanujanPi/PeriodicCarlson.lean` | 417 | 19 | Reusable 1-periodic Carlson strip theorem (`periodic_carlson_strip`) |
| `RamanujanPi/GourevitchUnconditional.lean` | 2,255 | 66 | Pole-free flawless WZ proof, Stirling-free Beta & split-product strip bounds, Gamma reflection evaluation, `gourevitch_series_identity` |
| `RamanujanPi/AxiomAudit.lean` | 22 | 10 `#print axioms` | Kernel dependency audit for exported definitions & theorems |
| `GourevitchProof.lean` | 4 | — | Root Lake build target |
| `Challenge.lean` | 24 | 1 | Palomar Comparator statement (deliberate `sorry`) |
| `Solution.lean` | 21 | 1 | Palomar Comparator solution |
| `scripts/verify_lean.sh` | 35 | — | Single-command build and axiom gate |
| `scripts/verify-comparator.sh` | 40 | — | Palomar Comparator run (Lean, nanoda, con-ron kernels) |

---

## AI-Assisted Provenance & Mathematical Credit

- **Mathematical Lineage:** Discovered numerically by Boris Gourevitch (2002) and popularized by Jesús Guillera (2003); proved analytically for the first time by Kam Cheong Au (*J. Symbolic Comput.* 130, 2025, `arXiv:2312.14051`) and simplified via a flawless WZ pair and Carlson's theorem by Jesús Guillera (`arXiv:2503.00570`, 2025).
- **AI-Assisted Provenance & Black-Box Verification:** Constructed using **Google Antigravity Orchestrator with Gemini 4 Neon High** (with Python/SymPy used strictly as an untrusted cross-check of polynomial identities before Lean kernel verification) and independently verified and minimally packaged using **GitHub Copilot**. The human author is not a specialist in the advanced complex-analytic, WZ, and Carlson-theorem techniques inside the proof and followed a kernel-checked black-box approach—auditing the compact zero-hypothesis target theorem, `AxiomAudit.lean`, and `./scripts/verify_lean.sh`—while the internal Lean proof scripts and advanced mathematical exposition in the accompanying paper were drafted by AI directly from the verified Lean 4 artifact.
- **Paper:** [`paper/Archive_CoP_PR.pdf`](./paper/Archive_CoP_PR.pdf)
- **GitHub repository:** https://github.com/pusulurikrishna/AIAssistedLeanGourevitch

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).

---

## Palomar Submission

This repository includes the small statement/solution pair and metadata needed
for the Palomar registry:

- [`Challenge.lean`](./Challenge.lean): audit surface; deliberately contains the
  single Challenge `sorry`.
- [`Solution.lean`](./Solution.lean): proved solution declaration.
- [`comparator.json`](./comparator.json): names the theorem Comparator compares.
- [`formalization.yaml`](./formalization.yaml): repository, source, automation,
  fidelity, and review metadata.
- [`scripts/verify-comparator.sh`](./scripts/verify-comparator.sh): runs
  Comparator with the Lean toolchain's NanoDa and con-ron kernels.
- [`scripts/check-lean-sources.py`](./scripts/check-lean-sources.py): checks
  Lean module headers and source limits.

After pushing a fixed commit, submit that full commit SHA through
https://submit.palomar-registry.org/ .
