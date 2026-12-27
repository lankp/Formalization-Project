/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientAdjunction
import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift

/-!
# Verdier quotients by the preimage of a subcategory

Let `F : C ⥤ D` be an exact functor that induces an equivalence `C/A ≌ D` for a triangulated
subcategory `A` of `C`.  Then `F` induces an equivalence `C/F⁻¹(N) ≌ D/N` for every triangulated
subcategory `N` of `D`.

## Main results

* `CategoryTheory.Functor.isEquivalence_mapVerdierQuotient_of_isEquivalence`: the equivalence.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of Lemma B.7.

## Tags

triangulated category, Verdier quotient, localization, equivalence
-/

public section

namespace CategoryTheory

open Limits Pretriangulated

namespace Functor

variable {C D C₁ C₂ D' : Type*} [Category* C] [Category* D] [Category* C₁] [Category* C₂]
  [Category* D'] [HasZeroObject C] [HasZeroObject C₂] [HasShift C ℤ] [HasShift C₂ ℤ]
  [Preadditive C] [Preadditive C₂] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C] [Pretriangulated C₂]

/-- Let `F : C ⥤ D` be an exact functor, `Φ : C₁ ⥤ D` an equivalence with quasi-inverse `Θ` and
`q ⋙ Φ ≅ F` for the Verdier quotient `q : C ⥤ C₁` by `A`, and `P : C₁ ⥤ C₂` the functor given by the
Verdier quotient `p` of `C` by `F⁻¹(N)`.  Then `P ∘ Θ` sends the objects of `N` to zero. -/
private theorem le_kernel_inverse_comp {A : ObjectProperty C} {N : ObjectProperty D}
    [N.IsClosedUnderIsomorphisms] {F : C ⥤ D} {q : C ⥤ C₁} [q.IsLocalization A.trW] (Φ : C₁ ≌ D)
    (α : q ⋙ Φ.functor ≅ F) {p : C ⥤ C₂} [p.CommShift ℤ] [p.IsTriangulated]
    [p.IsLocalization (N.inverseImage F).trW] {P : C₁ ⥤ C₂} (β : q ⋙ P ≅ p) :
    N ≤ (Φ.inverse ⋙ P).kernel := fun L hL ↦ by
  have := Localization.essSurj q A.trW
  let X := q.objPreimage (Φ.inverse.obj L)
  let i : q.obj X ≅ Φ.inverse.obj L := q.objObjPreimageIso _
  have hX : N (F.obj X) := N.prop_of_iso
    ((Φ.counitIso.app L).symm ≪≫ (Φ.functor.mapIso i).symm ≪≫ α.app X) hL
  exact ((N.inverseImage F).isZero_obj_of_isLocalization_trW p hX).of_iso
    ((P.mapIso i).symm ≪≫ β.app X)

variable [CategoryTheory.IsTriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [Preadditive C₁] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
  [Pretriangulated C₁]

/-- Let `F : C ⥤ D` be an exact functor, `q : C ⥤ C₁` the Verdier quotient by a triangulated
subcategory `A`, and `Φ : C₁ ⥤ D` an exact equivalence with `q ⋙ Φ ≅ F`.  Let `N` be a property of
the objects of `D`, closed under isomorphisms, whose preimage `K` in `C` is a triangulated
subcategory that contains `A`.  Then the functor `C/K ⥤ D/N` induced by `F` is an equivalence. -/
theorem isEquivalence_mapVerdierQuotient_of_isEquivalence {A K : ObjectProperty C}
    [A.IsTriangulated] [K.IsTriangulated] {N : ObjectProperty D} [N.IsClosedUnderIsomorphisms]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hK : K = N.inverseImage F) (hA : A ≤ K)
    (q : C ⥤ C₁) [q.CommShift ℤ] [q.IsTriangulated] [q.IsLocalization A.trW]
    (Φ : C₁ ⥤ D) [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence] (α : q ⋙ Φ ≅ F)
    (p : C ⥤ C₂) [p.CommShift ℤ] [p.IsTriangulated] [p.IsLocalization K.trW]
    (r : D ⥤ D') [r.IsLocalization N.trW] :
    (F.mapVerdierQuotient hK.le p r).IsEquivalence := by
  subst hK
  let Ψ := F.mapVerdierQuotient (le_refl (N.inverseImage F)) p r
  -- the functor `P : C/A ⥤ C/F⁻¹(N)`
  have hp : A ≤ p.kernel := fun X hX ↦
    (N.inverseImage F).isZero_obj_of_isLocalization_trW p (hA X hX)
  let P := p.liftVerdierQuotient hp q
  let β : q ⋙ P ≅ p := p.liftVerdierQuotientIso hp q
  -- the quasi-inverse `Θ` of `Φ` is exact
  let e := Φ.asEquivalence
  let Θ := e.inverse
  let adj : Φ ⊣ Θ := e.toAdjunction
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  -- the functor `Ξ : D/N ⥤ C/F⁻¹(N)`
  have hN : N ≤ (Θ ⋙ P).kernel := le_kernel_inverse_comp (A := A) e α β
  let Ξ := (Θ ⋙ P).liftVerdierQuotient hN r
  let γ : r ⋙ Ξ ≅ Θ ⋙ P := (Θ ⋙ P).liftVerdierQuotientIso hN r
  -- both composites of `Ψ` and `Ξ` are the identity
  let ζ : P ⋙ Ψ ≅ Φ ⋙ r := Localization.liftNatIso q A.trW (q ⋙ P ⋙ Ψ) (q ⋙ Φ ⋙ r) _ _
    (isoWhiskerRight β Ψ ≪≫ F.mapVerdierQuotientIso _ p r ≪≫ isoWhiskerRight α.symm r)
  let ε : Ξ ⋙ Ψ ≅ 𝟭 D' := Localization.liftNatIso r N.trW (r ⋙ Ξ ⋙ Ψ) (r ⋙ 𝟭 D') _ _
    (isoWhiskerRight γ Ψ ≪≫ isoWhiskerLeft Θ ζ ≪≫ isoWhiskerRight e.counitIso r)
  let η : Ψ ⋙ Ξ ≅ 𝟭 C₂ := Localization.liftNatIso p (N.inverseImage F).trW
    (p ⋙ Ψ ⋙ Ξ) (p ⋙ 𝟭 C₂) _ _
    (isoWhiskerRight (F.mapVerdierQuotientIso _ p r) Ξ ≪≫ isoWhiskerLeft F γ ≪≫
      isoWhiskerRight α.symm (Θ ⋙ P) ≪≫ isoWhiskerLeft q (isoWhiskerRight e.unitIso.symm P) ≪≫ β)
  exact (Equivalence.mk Ψ Ξ η.symm ε).isEquivalence_functor

end Functor

end CategoryTheory
