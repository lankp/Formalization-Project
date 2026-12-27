/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientAdjunction
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift
public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory

/-!
# Verdier quotients of equivalent triangulated categories

Let `G : C ⥤ C'` be an exact equivalence of triangulated categories, and let `A'` be a
triangulated subcategory of `C'`. Then `G` induces an equivalence from the Verdier quotient of `C`
by the preimage of `A'` to that of `C'` by `A'`. If exact functors `F : C ⥤ D` and `F' : C' ⥤ D'`
correspond to each other under `G` and a functor `H : D ⥤ D'`, then so do the functors that they
induce on the quotients.

## Main results

* `CategoryTheory.Functor.isLocalization_comp_trW`: the composite of `G` and a quotient functor of
  `C'` is a quotient functor of `C`.
* `CategoryTheory.Functor.isEquivalence_mapVerdierQuotient`: the functor induced by `G` on the
  quotients is an equivalence.
* `CategoryTheory.Functor.isEquivalence_liftVerdierQuotient`: the functor induced by a localization.
* `CategoryTheory.Functor.kernel_eq_inverseImage_kernel_of_iso`: the kernels.
* `CategoryTheory.Functor.exists_isEquivalence_liftVerdierQuotient_iso`: the functors on the
  quotients.

## References

* [Lan26m] P. Lank, Lemma 2.14.
* [Stacks] The Stacks Project, Tags 05RI and 05RJ.

## Tags

triangulated category, Verdier quotient, equivalence
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

variable {C C' D D' Q Q' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [Category* Q] [Category* Q']
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject C'] [HasShift C' ℤ] [Preadditive C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C']
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D']
  (G : C ⥤ C') [G.CommShift ℤ] [G.IsTriangulated] [G.IsEquivalence]
  {A : ObjectProperty C} {A' : ObjectProperty C'} [A'.IsClosedUnderIsomorphisms]
  (hG : A = A'.inverseImage G)

include hG in
/-- Let `G : C ⥤ C'` be an exact equivalence. The composite of `G` and a quotient functor of `C'` by
`A'` is a quotient functor of `C` by the preimage of `A'`. -/
theorem isLocalization_comp_trW (q' : C' ⥤ Q') [q'.IsLocalization A'.trW] :
    (G ⋙ q').IsLocalization A.trW := by
  subst hG
  refine IsLocalization.of_equivalence_source q' A'.trW (G ⋙ q') _ G.asEquivalence.symm
    (fun X Y f hf ↦ MorphismProperty.le_isoClosure _ _ ?_) (fun X Y f hf ↦ ?_)
    ((associator _ _ _).symm ≪≫ isoWhiskerRight G.asEquivalence.counitIso q' ≪≫ leftUnitor _)
  · refine (ObjectProperty.inverseImage_trW_iff A' G _).2 ?_
    exact (A'.trW.arrow_mk_iso_iff (Arrow.isoMk (G.asEquivalence.counitIso.app X)
      (G.asEquivalence.counitIso.app Y) (G.asEquivalence.counitIso.hom.naturality f).symm)).2 hf
  · exact Localization.inverts q' A'.trW _ ((ObjectProperty.inverseImage_trW_iff A' G _).1 hf)

include hG in
/-- If `G : C ⥤ C'` is an exact equivalence and `A` is the preimage of `A'`, then the functor
`C/A ⥤ C'/A'` induced by `G` is an equivalence. -/
theorem isEquivalence_mapVerdierQuotient (q : C ⥤ Q) [q.IsLocalization A.trW] (q' : C' ⥤ Q')
    [q'.IsLocalization A'.trW] : (G.mapVerdierQuotient hG.le q q').IsEquivalence := by
  have := G.isLocalization_comp_trW hG q'
  exact isEquivalence_of_iso (Localization.liftNatIso q A.trW (G ⋙ q') (G ⋙ q')
    (Localization.uniq q (G ⋙ q') A.trW).functor (G.mapVerdierQuotient hG.le q q') (Iso.refl _))

/-- If `F` and `F'` correspond to each other under a functor `G` and a fully faithful functor `H`,
then the kernel of `F` is the preimage of that of `F'`. -/
theorem kernel_eq_inverseImage_kernel_of_iso {C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] [Preadditive D] [Preadditive D'] {F : C ⥤ D} {F' : C' ⥤ D'}
    {G : C ⥤ C'} {H : D ⥤ D'} [H.Full] [H.Faithful] [H.PreservesZeroMorphisms]
    (α : F ⋙ H ≅ G ⋙ F') : F.kernel = F'.kernel.inverseImage G :=
  funext fun X ↦ propext ⟨fun h ↦ (H.map_isZero h).of_iso (α.symm.app X),
    fun h ↦ IsZero.of_full_of_faithful_of_isZero H _ (h.of_iso (α.app X))⟩

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (F' : C' ⥤ D') [F'.CommShift ℤ]
  [F'.IsTriangulated] (H : D ⥤ D') (α : F ⋙ H ≅ G ⋙ F') (hF : A ≤ F.kernel) (hF' : A' ≤ F'.kernel)
  (q : C ⥤ Q) [q.IsLocalization A.trW] (q' : C' ⥤ Q') [q'.IsLocalization A'.trW]

include hG α in
/-- Let `G : C ⥤ C'` be an exact equivalence and `H : D ⥤ D'` a functor with `H ∘ F ≅ F' ∘ G`, for
exact functors `F` and `F'` that kill `A` and `A'`, where `A` is the preimage of `A'`. Then there is
an equivalence `E` of the Verdier quotients with `E ∘ q ≅ q' ∘ G` that identifies the functors
induced by `F` and `F'`. -/
theorem exists_isEquivalence_liftVerdierQuotient_iso :
    ∃ E : Q ⥤ Q', E.IsEquivalence ∧ Nonempty (q ⋙ E ≅ G ⋙ q') ∧
      Nonempty (F.liftVerdierQuotient hF q ⋙ H ≅ E ⋙ F'.liftVerdierQuotient hF' q') := by
  have := G.isLocalization_comp_trW hG q'
  let e := Localization.compUniqFunctor q (G ⋙ q') A.trW
  refine ⟨(Localization.uniq q (G ⋙ q') A.trW).functor, inferInstance, ⟨e⟩,
    ⟨Localization.liftNatIso q A.trW (q ⋙ F.liftVerdierQuotient hF q ⋙ H)
      (q ⋙ (Localization.uniq q (G ⋙ q') A.trW).functor ⋙ F'.liftVerdierQuotient hF' q') _ _ ?_⟩⟩
  exact (associator _ _ _).symm ≪≫ isoWhiskerRight (F.liftVerdierQuotientIso hF q) H ≪≫ α ≪≫
    isoWhiskerLeft G (F'.liftVerdierQuotientIso hF' q').symm ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight e.symm _ ≪≫ associator _ _ _

omit [HasZeroObject C'] [HasShift C' ℤ] [Preadditive C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C'] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] in
/-- If an exact functor `F` that kills `A` is itself a Verdier localization at `A`, then the functor
that it induces on every Verdier quotient by `A` is an equivalence. -/
theorem isEquivalence_liftVerdierQuotient [F.IsLocalization A.trW] :
    (F.liftVerdierQuotient hF q).IsEquivalence :=
  isEquivalence_of_iso (Localization.liftNatIso q A.trW F F (Localization.uniq q F A.trW).functor
    (F.liftVerdierQuotient hF q) (Iso.refl _))

end CategoryTheory.Functor
