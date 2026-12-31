/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# The main theorems on relative Fourier–Mukai transforms of algebraic spaces

The main results of [GL26], each in the file of its subject; this module lists them, with their
notions.

* `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`: the
  notions (Noetherian, proper, flat, finite type, quasi-affine; `|X|`, closed points,
  representatives; the base change cube, `L(t')^*K`, `Φ_{L(t')^*K}`; "fully faithful / an
  equivalence on `D_qc`, `D^b_coh`"; `fm(K)`, `FM(K)`).
* `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/Openness/Setup.lean`:
  the hypotheses on the base change cube and on the kernel can be satisfied together.

## The results

Here `K` is a kernel on `Y₁ ×_{S'} Y₂` and `Φ_K` its transform.

* `Openness.isOpen_FMLocus_fmLocus_and_preimage_eq` (Theorem 1.2): the loci of the points of `S'` at
  which `Φ_K` is an equivalence, or fully faithful, are open and commute with base change.
* `BaseChange.isRelativelyPerfect_tfae` (Theorem 1.3): for a proper `f` and a pseudo-coherent
  complex, `f`-perfect and `f`-quasi-perfect are the same.
* `Equivalence.tfae_descentAscent_closedFibres` (Theorem 1.6): `Φ_K` is fully faithful, or an
  equivalence, if and only if it is so at the fibres over the closed points.
* `Elliptic.isEquivalenceOn_transformOver_idealSheaf` (Theorem 1.7): the ideal sheaf of the diagonal
  of an elliptic fibration gives an autoequivalence.
* `BaseChange.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace` (Corollary 6.18): a relatively
  perfect kernel stays so after a base change to a Noetherian algebraic space.
* `Equivalence.tfae_descentAscent` (Theorem 10.13): full faithfulness, or being an equivalence,
  ascends to and descends from quasi-affine base changes and fibres.
* `Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq` (Lemma 12.2): whether `Φ_K` is so at a point
  does not depend on the representative.
* `Openness.isOpen_FMLocus_and_isOpen_fmLocus` (Theorem 12.3): the two loci are open, for `K`
  relatively perfect over both factors.
* `Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq` (Corollary 12.4): they commute with base
  change.
* `Openness.isOpen_FMLocus_and_preimage_FMLocus_eq` (Theorem 12.9): the locus of equivalence is open
  and commutes with base change, for every `K ∈ D^b_coh`.

## Common conventions

* The base algebraic space is `S'`, an object of `AlgebraicSpaces B S hS`; `Y₁ ×_{S'} Y₂` is
  `pullback f₁ f₂`; `K ∈ D(Y₁ ×_{S'} Y₂)`.
* In the **base change cube** ([GL26, Setup 2.20]) `t : T ⟶ S'` is a morphism of Noetherian
  algebraic spaces and the `f_i : Y_i ⟶ S'` are proper and flat.  A statement that does not mention
  `T` takes only `S'` Noetherian (the existence of some Noetherian `T ⟶ S'` is automatic, `T = S'`).
* "relatively perfect over `Y_i`": `IsRelativelyPerfect` for the projection onto `Y_i`.  It includes
  `K ∈ D_qc`; the statements also state `Dqc K` explicitly.
* "pseudocoherent": `IsPseudoCoherent`; `D^b_coh`: `DbCoh`.
* A "resp." statement is stated once for `equiv : Bool` (`FFOrEquivOn`): `false` reads
  "fully faithful", `true` reads "an equivalence".
* Hypotheses and conclusions are read through the conventions of `Notions.lean` (the model of `|X|`
  and of its representatives; "on `D_qc`" and "on `D^b_coh`" as restriction to full subcategories).

## References

* [GL26]
-/

public section
