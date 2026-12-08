# Frankl's Union-Closed Sets Conjecture: Certified Lower Bound `c_UC > 38,513 / 100,000` (`38.513%`)

**Date:** December 8, 2026  
**Certified Bound:** $c_{\mathrm{UC}} \ge \frac{385\,130\,000\,001}{10^{12}} > 0.38513$ (`+39.5 ppm` over Astronage's Dec 4, 2026 `38.50905%` bound; `+13.9 ppm` over the `z = 0.38` continuous ODE ceiling `0.38511609`).

## Contents
- `PREPRINT_FRANKL_38513.md` — Standalone preprint manuscript.
- `astronage_record_breaker.py` — Standalone solver + pure-stdlib zero-float rational verifier (`fractions.Fraction` / `int`, zero `numpy`/`scipy`).
- `astronage_record_breaker_cert.json.gz` — Exact 123-stage rational dual LP certificate (`191,441` bytes; uncompressed SHA-256 `13f2526023e2b254199df8c03b34541bb76b3a968ede18b852523dfd33eb4aef`).
- `Low38513.lean` & `Mesh38513.lean` — Machine-checked Lean 4 modules (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`) verifying all parameter side conditions (`z = 31/100`, `rho = 49/100`, `w = 9/100`, `s0 = 61487/100000`) and all `133` `meshOK` intervals of `N = 134` (with `err = 1/312` on `[0.025, 0.05]`).

## 1-Command Independent Zero-Float Verification
```bash
python astronage_record_breaker.py --verify-only astronage_record_breaker_cert.json.gz
```
Expected output: `FINAL VERDICT: ACCEPT` (`rhs == 0`, `cH/S = +4.72675957e-6`, `cM = +4.87586633e-6`, `cL = +4.87608594e-6`, `eta = 10^-12`).
