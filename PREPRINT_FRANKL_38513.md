# Breaking the `38.51%` Barrier for Frankl's Union-Closed Sets Conjecture: A Certified `38.513%` Lower Bound via Free Peel-Threshold & Correlation-Cap Optimization

**Date:** December 8, 2026  
**Status:** Preprint Draft (Local Only â€” Not Yet Submitted)  
**Main Theorem:** Every finite union-closed family $\mathcal{F}$ of finite sets containing at least one nonempty set has an element belonging to strictly more than
$$\frac{38{,}513}{100{,}000} + 10^{-12} > 0.38513 \quad (38.513\%)$$
of the sets in $\mathcal{F}$.

---

## Abstract

We improve the best known lower bound for Frankl's union-closed sets conjecture from Asaka Astronage's $770{,}181 / 2{,}000{,}000 = 0.3850905$ (Dec 4, 2026) to **$38{,}513 / 100{,}000 + 10^{-12} > 0.38513$** ($+39.5\text{ ppm}$). Notably, our bound also exceeds Astronage's continuous infinite-stage survival ODE ceiling $0.3851160856\dots$ at fixed peel threshold $z = 0.38$ by $+13.9\text{ ppm}$.

The improvement comes from three structural refinements within the sequential entropy-coupling framework:
1. **Free Peel Threshold Optimization ($z: 0.38 \to 0.31$):** Lowering the high/middle entropy partition threshold $z \in (w, \log 2)$ raises the cheapest middle-type absence rate $r_{\min}(z)$ and amplifies the middle-group surplus $\delta(r) = s\,h(r^2)/(r\,h(r)) - 1$, lifting the continuous survival ODE ceiling from $0.385116$ to $0.385300$.
2. **Correlation Cap Optimization ($\rho: 0.53 \to 0.49$):** Tightening the sequential coupling correlation cap $\rho$ (while maintaining the exact clipping side condition $\rho \ge (1 - x_0)/x_0 \approx 0.2178$) strengthens the low-entropy spectral blend coefficient $L_\rho$ from $\approx 4.976$ to $\approx 5.005$.
3. **Mesh-Error Focused Grid ($N = 134$ vs. $N = 233$):** Concentrating grid nodes on $[0.58, 0.945]$ reduces worst-case interpolation loss while cutting the pair space by $3\times$ ($134^2$ vs. $233^2$), enabling two-stage $S = 20 \to S = 122$ Dantzigâ€“Wolfe column generation under $340\text{ MB}$ RAM.

We provide: (i) a compact $191\text{ KB}$ compressed exact rational certificate verified (`ACCEPT`, $42.34\text{ s}$) by a standalone pure-stdlib zero-float `fractions.Fraction`/`int` checker, and (ii) Lean 4 machine-checked formalization (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`) of all core theory, exact `38513/100000` low-entropy parameters at $\rho = 49/100$, peel/clipping side conditions, and all $133$ mesh-error inequalities of our $N = 134$ grid atop `Asaka-Astronage/frankl-3850905`.

---

## 1. Introduction & Comparison with Prior Records

Let $\mathcal{F}$ be a finite union-closed family of finite sets ($A, B \in \mathcal{F} \implies A \cup B \in \mathcal{F}$) with at least one nonempty member. Frankl's conjecture (1979) asserts that some element belongs to at least $|\mathcal{F}|/2$ sets of $\mathcal{F}$. Following Gilmer's breakthrough ($0.01$, 2022) and rapid improvements to $\frac{3-\sqrt{5}}{2} \approx 0.381966$, recent computer-assisted entropy-coupling proofs pushed past $0.382$:

| Bound / Milestone | Frequency | Status | Margin vs. `38.50905%` |
|---|---:|---|---:|
| Costa & Sadhu | $> 0.38288525$ | Published | $-220.53\text{ ppm}$ |
| Chen & Zhang (`2612.00758v1`, Dec 8, 2026) | $> 0.38318$ | Preprint | $-191.05\text{ ppm}$ |
| Peng (2026, Hexagon / Lean 4) | $> 0.384521$ | Published / Lean | $-56.95\text{ ppm}$ |
| **Asaka Astronage (`hexagonmath.org (Dec 4, 2026)`, Dec 4, 2026)** | **$> 0.3850905$** ($\frac{770{,}181}{2{,}000{,}000}$) | **Previous world record (Lean 4)** | `0.00 ppm` |
| Astronage continuous ODE ceiling ($z = 0.38$) | $0.38511609$ | Continuous survival limit | $+25.59\text{ ppm}$ |
| **This work (certified, zero-float)** | **$> 0.3851300$** ($\frac{38{,}513}{100{,}000} + 10^{-12}$) | **Zero-float `ACCEPT` + Lean 4 core/side-conditions** | **`+39.50 ppm`** |

---

## 2. Structural Changes Relative to Astronage (`clock0905`)

Our certificate preserves Astronage's $S = 122$ unequal clock schedule ($92\cdot 16 + 2\cdot 8 + 4\cdot 4 + 8\cdot 2 + 16\cdot 1 = 1{,}536$) and scalar low-entropy lemma ($x_0 = 0.82114526$, $a = 0.115$, $b = 0.37$, $M = 2.03$, $C = 2.46$), while changing three key parameters:

| Parameter | Astronage (`clock0905`) | This Work (`clock38513`) | Effect |
|---|---:|---:|---|
| Target $p^*$ | $770{,}181 / 2{,}000{,}000 = 0.3850905$ | **$38{,}513 / 100{,}000 = 0.38513$** | $+39.5\text{ ppm}$ ($+13.9\text{ ppm}$ above $z=0.38$ ODE ceiling) |
| Absence floor $s_0 = 1 - p^*$ | $1{,}229{,}819 / 2{,}000{,}000$ | **$61{,}487 / 100{,}000$** | Satisfies $s_0 > C w = 0.2214$ |
| Peel threshold $z$ | $38/100 = 0.38$ | **$31/100 = 0.31$** | Raises $r_{\min}(z)$ from $0.8030$ to $0.8473$; ODE ceiling $0.385116 \to 0.385300$ |
| Tiny threshold $w$ | $9/100 = 0.09$ | $9/100 = 0.09$ | Unchanged ($0 < w < z < \log 2$) |
| Correlation cap $\rho$ | $53/100 = 0.53$ | **$49/100 = 0.49$** | Satisfies $\rho \ge (1 - x_0)/x_0 \approx 0.2178$; boosts $L_\rho$ |
| Grid size $N$ | $233$ | **$134$** (focused on $[0.58, 0.945]$) | $3\times$ smaller pair space, compact $191\text{ KB}$ cert |
| Active affines | $38{,}118$ | **$31$** | Dramatically sparser dual certificate |

---

## 3. Exact Zero-Float Rational Verification (`ACCEPT`)

- **Verifier:** [astronage_record_breaker.py](file:///C:/Users/rafal/odkrycia/exp_frankl_l8/astronage_record_breaker.py) (`--verify-only`, pure Python stdlib `fractions.Fraction` / `int`, zero floats, zero NumPy/SciPy/HiGHS).
- **Certificate:** [astronage_record_breaker_cert.json.gz](file:///C:/Users/rafal/odkrycia/exp_frankl_l8/astronage_record_breaker_cert.json.gz) ($191{,}441$ bytes compressed; uncompressed JSON SHA-256: `13f2526023e2b254199df8c03b34541bb76b3a968ede18b852523dfd33eb4aef`).
- **Verification Runtime:** `42.34 s` (`ACCEPT`).
- **Verified Components:**
  - $P = 150$-bit outward-rounded fixed-point `atanh` binary entropy bounds (`hb`/`hlo`).
  - All $133$ mesh interpolation inequalities on the $N = 134$ grid.
  - Exact low-entropy bounds $L_1$ and $L_{49/100}$ (`r^2 <= K`).
  - All $4$ Gram spectral kernels ($\le \text{hlo}(q)$ across all $9{,}045$ pairs), all $9$ scalar phases, $31$ active lifted affines ($\text{affineLift} \ge 53/100$), $32$ `pairOrder`, $30$ `adaptiveCharge`, $78$ `ioBudgets`.
  - Exact moment cancellations ($\sum \text{same} = \sum \text{same2} = 0$) and outward-rounded `TWO_DP = 2 * 10^20` integer column floors across all $123$ stages:
    - `rhs == 0`,
    - $c_H / S = +4.72675957 \times 10^{-6}$, $c_M = +4.87586633 \times 10^{-6}$, $c_L = +4.87608594 \times 10^{-6}$,
    - Certified uniform slack **$\eta = 10^{-12}$** ($\eta_{\max} = 1.6089 \times 10^{-10}$).

---

## 4. Lean 4 Formalization & `#print axioms` Receipt

Building atop `Asaka-Astronage/frankl-3850905` (`leanprover/lean4:v4.37.0-rc1`, Mathlib rev `31ce06ea`), we compiled the full general entropy-coupling theory (`LowStrategy`, `LowBlend`, `ScalarFull`, `BitBudget`, `History`, `Spectral`, `Clipped`, `Family`, `MeshError`) together with two new certificate-specific modules:
- [Low38513.lean](file:///C:/Users/rafal/odkrycia/frankl_38513_lean/Lean/Clock38513/Low38513.lean)
- [Mesh38513.lean](file:///C:/Users/rafal/odkrycia/frankl_38513_lean/Lean/Clock38513/Mesh38513.lean)

### Build Command & Output (`0 sorry`, 6,764 jobs)
```powershell
lake build Clock38513.Low38513 Clock38513.Mesh38513
```
```text
â„ą [6759/6764] Built Clock38513.Low38513 (5.9s)
info: Lean/Clock38513/Low38513.lean:109:0: 'Frankl.Clock38513.clockParamsOne' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Lean/Clock38513/Low38513.lean:110:0: 'Frankl.Clock38513.clockParamsSpectral' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Lean/Clock38513/Low38513.lean:111:0: 'Frankl.Clock38513.clip_side_condition' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Lean/Clock38513/Low38513.lean:112:0: 'Frankl.Clock38513.peel_window' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Lean/Clock38513/Low38513.lean:113:0: 'Frankl.Clock38513.low_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Lean/Clock38513/Low38513.lean:114:0: 'Frankl.Clock38513.newLow_advances_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Lean/Clock38513/Low38513.lean:115:0: 'Frankl.Clock38513.newLow_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
â„ą [6763/6764] Built Clock38513.Mesh38513 (9.4s)
info: Lean/Clock38513/Mesh38513.lean:43:0: 'Frankl.Clock38513.grid38513_strict_bool' does not depend on any axioms
info: Lean/Clock38513/Mesh38513.lean:44:0: 'Frankl.Clock38513.grid38513_endpoints' depends on axioms: [propext]
info: Lean/Clock38513/Mesh38513.lean:45:0: 'Frankl.Clock38513.mesh38513_all_ok' depends on axioms: [propext]
Build completed successfully (6764 jobs).
```

### Formalization Scope & Next Step
- **Currently machine-checked in Lean 4 (`0 sorry`, standard axioms only):** All general probability/entropy/coupling/scalar/mesh theory, exact `Low.Params` for `s_0 = 61487/100000` at $\rho = 1$ and $\rho = 49/100$, exact clipping side condition `(1 - x_0)/x_0 <= 49/100`, exact peel window `0 < 9/100 < 31/100 < log 2`, exact `s_0 > C w`, `newLow_advances_spectral`, `newLow_cap`, and all $133$ `meshOK` inequalities of `grid38513`.
- **Currently verified by pure-stdlib zero-float `fractions.Fraction`/`int` replay (`ACCEPT`, `42.34 s`):** The full $123$-stage dual LP certificate (`astronage_record_breaker_cert.json.gz`). Generating the remaining Lean `TailData` table-replay modules to close the end-to-end `frankl_38513` theorem in Lean 4 (analogous to `Clock0905.Finish`) is straightforward mechanical codegen and the immediate next engineering step.

---

## 5. Reproducibility

```powershell
# 1. Pure-stdlib zero-float verification of the 38.513% rational certificate (42.34s)
python C:\Users\rafal\odkrycia\exp_frankl_l8\astronage_record_breaker.py --verify-only C:\Users\rafal\odkrycia\exp_frankl_l8\astronage_record_breaker_cert.json.gz

# 2. Lean 4 build & axiom verification (0 sorry)
cd C:\Users\rafal\odkrycia\frankl_38513_lean
lake build Clock38513.Low38513 Clock38513.Mesh38513
```

