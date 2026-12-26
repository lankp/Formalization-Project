/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Uniqueness

/-!
# The comparison of two derived tensor products is the only one compatible with `toTensor`

Let `R` be a sheaf of commutative rings on a small site, and let `T`, `T'` be two derived tensor
products over `R` (`Stacks.DerivedTensor.RingedSite.DerivedTensorProduct`, Stacks 06YU), each a
bifunctor on `D(R)` with the canonical map `toTensor K L : K ⊗^L L ⟶ Tot(K ⊗_R L)` of
Stacks 0FPH. The comparison `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.tensorIso`
carries `T.toTensor` to `T'.toTensor`
(`Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.tensorIso_hom_app_app_comp_toTensor`).
This file proves that it is the only natural transformation `T.tensor ⟶ T'.tensor` that does, so
that the datum is unique up to a unique isomorphism compatible with `toTensor`.

## Main results

* `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.eq_tensorIso_hom`: a natural
  transformation `T.tensor ⟶ T'.tensor` carrying `T.toTensor` to `T'.toTensor` is the comparison.

## Implementation notes

A natural transformation out of `D(R) × D(R)` is determined by its values at pairs of complexes,
since `DerivedCategory.Q` is a localization. At a pair of complexes, the value is read from a pair
of K-flat resolutions, which exist by Stacks 06YF; there both `toTensor` maps are the K-flat
comparisons, which are invertible.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u d

namespace Stacks.DerivedTensor.RingedSite.DerivedTensorProduct

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Modules R)]
  [(Stacks.SheafOfModules.Tensor.sheafTensor R).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (Stacks.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

/-- A natural transformation of bifunctors on `D(R)` at a pair of complexes, read through
morphisms `p : P ⟶ K`, `q : N ⟶ L` into them. -/
private theorem map_comp_map_comp_app_app {T T' : DerivedTensorProduct R}
    (τ : T.tensor ⟶ T'.tensor) {K L P N : CochainComplex (Modules R) ℤ} (p : P ⟶ K)
    (q : N ⟶ L) :
    (T.tensor.map (DerivedCategory.Q.map p)).app (DerivedCategory.Q.obj N) ≫
        (T.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map q) ≫
        (τ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      (τ.app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj N) ≫
        (T'.tensor.map (DerivedCategory.Q.map p)).app (DerivedCategory.Q.obj N) ≫
        (T'.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map q) := by
  rw [(τ.app _).naturality, ← Category.assoc, NatTrans.naturality_app, Category.assoc]

/-- **The comparison of two derived tensor products is the only natural transformation carrying
the canonical map to the total tensor complex of the first to that of the second.** -/
theorem eq_tensorIso_hom (T T' : DerivedTensorProduct R) (θ : T.tensor ⟶ T'.tensor)
    (hθ : ∀ K L : CochainComplex (Modules R) ℤ,
      (θ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫ T'.toTensor K L =
        T.toTensor K L) :
    θ = (tensorIso R T T').hom := by
  refine Localization.natTrans₂_ext DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso (Modules R) (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso (Modules R) (ComplexShape.up ℤ)) fun K L ↦ ?_
  obtain ⟨P, p, hP₀, hp⟩ := exists_kFlat_quasiIso R K
  obtain ⟨N, q, hN₀, hq⟩ := exists_kFlat_quasiIso R L
  have hP : Stacks.SheafOfModules.KFlat R P := hP₀
  have hN : Stacks.SheafOfModules.KFlat R N := hN₀
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  have : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  have hθPN : (θ.app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj N) =
      (T.comparison P N hP hN).hom ≫ (T'.comparison P N hP hN).inv := by
    rw [Iso.eq_comp_inv, ← T'.toTensor_eq_comparison P N hP hN, hθ,
      T.toTensor_eq_comparison P N hP hN]
  rw [← cancel_epi ((T.tensor.map (DerivedCategory.Q.map p)).app (DerivedCategory.Q.obj N) ≫
      (T.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map q))]
  simp only [Category.assoc]
  rw [map_comp_map_comp_app_app, map_comp_map_comp_app_app, hθPN,
    tensorIso_hom_app_app R T T' P N hP hN]

end Stacks.DerivedTensor.RingedSite.DerivedTensorProduct
