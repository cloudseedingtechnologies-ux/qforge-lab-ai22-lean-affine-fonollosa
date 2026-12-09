# qforge-lab-ai22-lean-affine-fonollosa

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Two Campaign 33 Lean 4.36 dual-kernel packages: an affine short discrete-log collision lemma and a Fonollosa upper-bound statement, each paired with a Challenge file for comparator-style checking.

Classical formal math only; no quantum hardware used.

## Key results

| Item | Value | Framing | Source |
|---|---|---|---|
| Affine short DL collision | Lean proof + Challenge | finite Lean 4.36 + nanoda | `lean/ANTIGRAVITY_AI2_2_AffineShortDLCollision.lean` |
| Fonollosa upper bound | Lean proof + Challenge | finite Lean 4.36 + nanoda | `lean/ANTIGRAVITY_AI2_2_FonollosaUpperBound.lean` |
| Audit note | LEAN_OK_NANODA_OK (C33 Phase A) | audit receipt | `receipts/REVIEW_SUMMARY_C33A.md` |

## How to verify

```bash
lean436-check.sh lean/ANTIGRAVITY_AI2_2_AffineShortDLCollision.lean
lean436-check.sh lean/ANTIGRAVITY_AI2_2_FonollosaUpperBound.lean
```

## Layout

- `lean/` — proofs and Challenge statements
- `receipts/` — C33 Phase A audit notes

## Scope and limits

- Finite machine-checked lemmas only.

## Related repos

Other public `qforge-lab-*` packages in this org:

- [qforge-lab-bb-circuits](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-circuits) — Circuit-level checks for bivariate-bicycle qLDPC codes (schedules, Stim, DRAT)
- [qforge-lab-bb-codes](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-codes) — Independent distance lower/upper checks for BB-144 and BB-192
- [qforge-lab-bb-w7-asymmetric-c34prep](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-w7-asymmetric-c34prep) — Asymmetric weight-7 bivariate-bicycle constructions and prep artifacts
- [qforge-lab-bh4-catalog](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bh4-catalog) — Catalog of BH4-related finite constructions and checkers
- [qforge-lab-c36-z127-exact-d16-and-peel-gate](https://github.com/cloudseedingtechnologies-ux/qforge-lab-c36-z127-exact-d16-and-peel-gate) — CPU-verified EXACT d ≥ 16 for two [[1778,56,≤64]] Z127 2BGA codes, plus a pre-silicon sm_86 peel-kernel gate
- [qforge-lab-carbon-lean-c34prep](https://github.com/cloudseedingtechnologies-ux/qforge-lab-carbon-lean-c34prep) — Carbon/Cobalt Lean 4.36 dual-kernel proof suite (#1–#50)
- [qforge-lab-fonollosa-n10-641-755](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-641-755) — Fonollosa N_min(10) band receipts for moduli 641-755
- [qforge-lab-fonollosa-n10-closure-1016](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-closure-1016) — Conditional exact settlement N_min(10)=1016 with 569-1015 chain
- [qforge-lab-fonollosa-n11-analytic-1028](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n11-analytic-1028) — Lean N_min(11) ≥ 1028 analytic kill and mod-8 cap c_8 ≤ 4
- [qforge-lab-fonollosa-n11-analytic-1038-lean50](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n11-analytic-1038-lean50) — Lean proofs #44–#50: machine-checked N_min(11) ≥ 1038 (50/50 dual-kernel vault)
- [qforge-lab-j1j2-singlet-triplet-crossing-brackets](https://github.com/cloudseedingtechnologies-ux/qforge-lab-j1j2-singlet-triplet-crossing-brackets) — Certified singlet-triplet crossing brackets for the J1-J2 Heisenberg ring, N = 16–34
- [qforge-lab-lean-fonollosa-bb](https://github.com/cloudseedingtechnologies-ux/qforge-lab-lean-fonollosa-bb) — Lean + ledger tooling around Fonollosa / BB finite results
- [qforge-lab-lean-qpe](https://github.com/cloudseedingtechnologies-ux/qforge-lab-lean-qpe) — Lean formalizations of QPE coset law and Shor end-to-end lemmas
- [qforge-lab-nonabelian-2bga-w8-sl2f8-z127](https://github.com/cloudseedingtechnologies-ux/qforge-lab-nonabelian-2bga-w8-sl2f8-z127) — Non-abelian 2BGA / SL(2,F8) distance frontier (exact and upper bounds)
- [qforge-lab-nonabelian-frobenius-bb-w7](https://github.com/cloudseedingtechnologies-ux/qforge-lab-nonabelian-frobenius-bb-w7) — Non-abelian Frobenius BB codes with exact zero-DRAT distances
- [qforge-lab-shor-credit-study](https://github.com/cloudseedingtechnologies-ux/qforge-lab-shor-credit-study) — Finite classical Shor post-processing credit study with null baselines
- [qforge-lab-starlight-30q-frobenius-v164](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-30q-frobenius-v164) — <=30-qubit classical Frobenius statevector kernels + V164 exact-integer LLL
- [qforge-lab-starlight-lightning](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-lightning) — Starlight/Lightning quantum-language and simulation stack artifacts
- [qforge-lab-starlight-v165-long-register](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-v165-long-register) — V164 two-shot decoder with a longer phase register (2000 seeded trials, bound comparison)
- [qforge-lab-symons192-exact-d16-closure](https://github.com/cloudseedingtechnologies-ux/qforge-lab-symons192-exact-d16-closure) — EXACT distance d=16 closure for Symons-192 [[192,20]]
- [qforge-lab-symons192-w15-cover-c33](https://github.com/cloudseedingtechnologies-ux/qforge-lab-symons192-w15-cover-c33) — DRAT-certified d>=15 cover ledger for Symons-192 (pre-exact-d16)
- [qforge-lab-zerospill-sm86-gpu-engines](https://github.com/cloudseedingtechnologies-ux/qforge-lab-zerospill-sm86-gpu-engines) — Zero-spill sm_86 GPU engines: live Fonollosa beachhead + pre-silicon stacks

## License

MIT — see [`LICENSE`](LICENSE).
