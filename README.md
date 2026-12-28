# hull-rank-reciprocity-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Rank Reciprocity and Side-Count Recovery for Noncrossing Hull Partitions* (Concept DOI `10.5281/zenodo.22669966`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `HullRankReciprocity.VerifyRoot`
- **Audited endpoints** (`HullRankReciprocity/AxiomAudit.lean`):
  - `Proofs.HullRankReciprocity.HR_ASM.R_eq_R_alg`
  - `Proofs.HullRankReciprocity.HR_ASM.hr_cor_reciprocity`
  - `Proofs.HullRankReciprocity.HR_ASM.rank_symmetric_iff`
  - `Proofs.HullRankReciprocity.HR_ASM.hr_cor_mean_and_inequalities`
  - `Proofs.HullRankReciprocity.HR_ASM.hr_thm_recovery`
  - `Proofs.HullRankReciprocity.HR_ASM.triangle_witness`
  - `Proofs.HullRankReciprocity.HR_ASM.triangle_card`
  - `Proofs.HullRankReciprocity.HR_ASM.hr_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
