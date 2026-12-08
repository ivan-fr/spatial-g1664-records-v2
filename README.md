# Spatial $G_{1664}$ (v2): 792 Minimally Infinitesimally Rigid Real Embeddings in $\mathbb{R}^3$ and Formally Verified $\Omega(2.70987^{|V|})$ Lower Bound

[![CI](https://github.com/ivan-fr/spatial-g1664-records-v2/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/spatial-g1664-records-v2/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24970812.svg)](https://doi.org/10.5281/zenodo.24970812)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.00798-purple.svg)](https://hexagonmath.org/2612.00798)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Archive & Preprint:** Zenodo [`10.5281/zenodo.24970812`](https://zenodo.org/records/24970812) (Concept DOI [`10.5281/zenodo.24970811`](https://doi.org/10.5281/zenodo.24970811)) | HexagonMath [`hexagon:2612.00798`](https://hexagonmath.org/2612.00798) | [paper/main.pdf](paper/main.pdf)  
**Assisted by:** Google Gemini Neon

---

## Summary of New World Record

We exhibit an exact small-integer ($Q = 2000$) spatial bar-and-joint witness for the 10-vertex, 24-edge minimally rigid spatial graph $G_{1664}$ (canonical graph encoding `4894450217603`, generic complex embedding count $c_3(G_{1664}) = 1664$) admitting at least:

- **396** pairwise distinct positively oriented $K_4$-fixed real embeddings in $\mathbb{R}^3$,
- **792 / 1664** ($47.60\%$) pairwise distinct $SE(3)$-normalized real embeddings in $\mathbb{R}^3$ (doubled via $z$-reflection across the integer base triangle), EVERY ONE unconditionally certified **minimally infinitesimally rigid**,
- **$2 \cdot 396^k$** pairwise distinct minimally infinitesimally rigid $SE(3)$-normalized real embeddings for the $(6k+4)$-vertex, $(18k+6)$-edge $K_4$-fan family $\mathrm{Fan}_{1664}(k)$, establishing a new world-record asymptotic spatial lower bound:
  $$\Omega\bigl(396^{|V|/6}\bigr) = \Omega\bigl(2.70987^{|V|}\bigr).$$

| Construction | $\|V_0\|$ | Base | $c_3(G)$ | Real $SE(3)$ | Fan Factor | Asymptotic Base |
|---|---:|---|---:|---:|---:|---:|
| Bartzos et al. (2018–2022) | 8 | $K_3$ | 160 | 132 | 132 | $132^{1/5} \approx 2.65532$ |
| $G_{160}$ ([Zenodo 10.5281/zenodo.24747112](https://doi.org/10.5281/zenodo.24747112)) | 8 | $K_3$ | 160 | 144 | 144 | $144^{1/5} \approx 2.70192$ |
| $G_{1664}$ v1 ([Zenodo 10.5281/zenodo.24760365](https://doi.org/10.5281/zenodo.24760365)) | 10 | $K_4$ | 1664 | 780 | 390 | $390^{1/6} \approx 2.70299$ |
| **$G_{1664}$ v2 (this repo)** | **10** | **$K_4$** | **1664** | **792** | **396** | **$396^{1/6} \approx 2.70987$** |

---

## Exact Integer $K_4$ Witness (`Q = 2000`)

- **Base $K_4$ coordinates:** `p0 = (0, 0, 0)`, `p1 = (407, 0, 0)`, `p2 = (244, 2000, 0)`, `p3 = (137, 337, 316)`
- **Squared edge lengths (`l2`, all 24 in `[27503, 12217812]`):**  
  `[165649, 4059536, 4026569, 232194, 286325, 2876874, 209816, 75684, 181081, 3990639, 7958974, 7733729, 7925135, 12217812, 901394, 747736, 688649, 740436, 743447, 352376, 27503, 177831, 50628, 7716778]`
- **Dyadic Krawczyk parameters:** `BC = 48`, `BA = 24`, `BR = 28` (`r = 2^-28`), `max ||AF(c)||_inf / r = 4.77e-7`, `max kappa = 1.98e-3 <= 0.5`
- **SHA-256 (`witness_g1664_396.json`):** `f8f189af7e885521f34a913bdc0b7ad4873f18a3e8ed8f5d8c9737135b4a5a05`

---

## Pure-Kernel Lean 4.36.0 Formal Proofs

Every theorem in [`lean/SpatialG1664V2.lean`](lean/SpatialG1664V2.lean) is verified unconditionally in **pure-kernel Lean 4.36.0** with **zero `sorry`**, **zero `native_decide`**, and strictly the standard foundations `[propext, Classical.choice, Quot.sound]`:

- `SpatialG1664V2.se3_fixing_base_is_id`
- `SpatialG1664V2.g1664_has_396_posK4_minimally_rigid_embeddings`
- `SpatialG1664V2.g1664_has_792_minimally_rigid_embeddings`
- `SpatialG1664V2.fan_g1664_asymptotic_lower_bound`
- `SpatialG1664V2.asymptotic_growth_rate_record`

The 396 exact integer Krawczyk certificates are sharded across 12 parallel Lean modules (`Certs01.lean`..`Certs12.lean`, 33 roots each) sorted strictly in coordinate 0 (`min gap = 345,382,402,137 > 164,691 * 2r * 2^48`) for $O(N)$ kernel distinctness verification.

---

## Repository Layout

- `witness_g1664_396.json` — Exact integer witness and all 396 dyadic Krawczyk certificates (`SHA256SUMS`)
- `lean/` — Complete Lean 4.36.0 formalization (`Graph`, `Krawczyk`, `Rigidity`, `Asymptotic`, `Certs01..Certs12`, `Embeddings792`, `SpatialG1664V2`, `CheckAxioms`)
- `scripts/verify_310digits.py` — Standalone independent 320-digit `mpmath` verifier (SHA-256, graph isomorphism, exact Krawczyk bounds, residual $< 10^{-320}$, full-rank Jacobian, pairwise separation)
- `scripts/generate_lean_certs.py` — Reproducible generator from `witness_g1664_396.json` to the 12 Lean shard modules
- `paper/main.tex` and `paper/main.pdf` — Pure 7-bit ASCII LaTeX preprint and compiled PDF
- `.github/workflows/ci.yml` — Automated CI verifying Lean 4.36.0 proofs + axiom audit, 310-digit Python verifier, and Tectonic PDF build

## Verification Commands

```bash
# 1. Verify witness checksum and 320-digit mpmath roots
sha256sum -c SHA256SUMS
python3 scripts/verify_310digits.py

# 2. Verify Lean 4.36.0 proofs and strict axiom footprint
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## License

MIT License (see [`LICENSE`](LICENSE)).
