/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/AffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import SchemeTheory.Varieties.Pullback.StalkTensor

/-!
# An affine local model for a base change of the ground field

Let `X` be a scheme over a field `k` and let `K / k` be a field extension. Above an affine open
neighbourhood `U` of a point of `X`, the base change of `X` to `K` is the spectrum of
`Γ(X, U) ⊗[k] K`. Under this description the map on local rings is the localization of the
inclusion of the left tensor factor, and the canonical map from the pushout `𝒪_{X,x} ⊗[k] K` to
the local ring of the base change is a localization at the contracted maximal ideal. This is the
local computation behind the description of the local rings of a base change in Tag 0C4Y.

## Main results

* `AlgebraicGeometry.stalkBaseChange_isLocalization` identifies the canonical map from the pushout
  `𝒪_{X,x} ⊗[k] K` to the target stalk as localization at its contracted maximal ideal.

## Implementation notes

The inverse image of `U` in the chosen pullback is used as the base-changed open. Equality with
an affine spectrum is represented by an isomorphism commuting with the projection to `U`. The
local-ring assertion is represented by an isomorphism in the arrow category, which records
simultaneously the identifications of both stalks and of the map between them. The pushout
characterization additionally records the maps from both tensor factors and uses
`IsLocalization.AtPrime` with the algebra structure induced by their canonical map to the stalk.
All rings lie in the universe of `CommRingCat` used by `Scheme`.

## References

* [Stacks Project, Tag 0C4Y](https://stacks.math.columbia.edu/tag/0C4Y), whose proof this is the
  local input to
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! The statement that used to stand here as `specMap_fieldToStalk` is
`AlgebraicGeometry.specMap_stalkStructureMap` of
`library/SchemeTheory/Varieties/Pullback/StalkTensor.lean`, which is public and has the same
statement and the same proof. The copy is deleted and the two consumers below use it. -/

/- `stalkMap_isIso_of_flat_preimmersion` stood here, one of four private copies of one
statement. All four are replaced by the public
`AlgebraicGeometry.isIso_stalkMap_of_flat_isPreimmersion`,
`library/SchemeTheory/Schemes/Pullback/StalkFromSpecStalk.lean:68`, whose proof is the same
and which every one of the four modules already imported. -/

/-- If `Y.fromSpecStalk y` factors as `Spec.map φ ≫ w` through a flat preimmersion
`w : Spec A ⟶ Y`, then `𝒪_{Y,y}` is the localization of `A` at the contraction of its maximal
ideal. -/
theorem isLocalization_atPrime_of_SpecMap_comp_eq_fromSpecStalk {A : CommRingCat.{u}}
    {Y : Scheme.{u}} {y : Y} (φ : A ⟶ Y.presheaf.stalk y) (w : Spec A ⟶ Y) [Flat w]
    [IsPreimmersion w] (hfac : Spec.map φ ≫ w = Y.fromSpecStalk y) :
    letI : Algebra A (Y.presheaf.stalk y) := φ.hom.toAlgebra
    IsLocalization.AtPrime (Y.presheaf.stalk y)
      (Ideal.comap φ.hom (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))) := by
  let C := Y.presheaf.stalk y
  let q : Spec A := Spec.map φ (IsLocalRing.closedPoint C)
  have : IsIso (w.stalkMap q) := isIso_stalkMap_of_flat_isPreimmersion w q
  let ρ : (Spec A).presheaf.stalk q ⟶ C := Scheme.stalkClosedPointTo (Spec.map φ)
  have hρcomp : IsIso (w.stalkMap q ≫ ρ) := by
    have h : IsIso (Scheme.stalkClosedPointTo (Spec.map φ ≫ w)) := by
      rw [hfac, Scheme.stalkClosedPointTo_fromSpecStalk]
      infer_instance
    change IsIso (w.stalkMap ((Spec.map φ) (IsLocalRing.closedPoint C)) ≫
      Scheme.stalkClosedPointTo (Spec.map φ))
    rw [← Scheme.stalkClosedPointTo_comp]
    exact h
  have : IsIso ρ := (isIso_comp_left_iff _ _).mp hρcomp
  let : Algebra A ((Spec A).presheaf.stalk q) := StructureSheaf.stalkAlgebra A q
  have hmap : CommRingCat.ofHom (algebraMap A ((Spec A).presheaf.stalk q)) ≫ ρ = φ := by
    change ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ q trivial) ≫ ρ = φ
    rw [Category.assoc, Scheme.germ_stalkClosedPointTo_Spec]
    simp
  let e : ((Spec A).presheaf.stalk q : Type u) ≃+* C :=
    (asIso ρ).commRingCatIsoToRingEquiv
  let : Algebra A C := φ.hom.toAlgebra
  let ae : ((Spec A).presheaf.stalk q : Type u) ≃ₐ[A] C :=
    AlgEquiv.ofRingEquiv (f := e) (fun r => DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hmap) r)
  have : q.asIdeal.IsPrime := q.2
  have : IsLocalization.AtPrime ((Spec A).presheaf.stalk q) q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A q
  exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl ae

/-- The canonical map `𝒪_{X,x} ⊗[k] K → 𝒪_{Y,y}`, represented by a pushout in
`CommRingCat`, is localization at the inverse image of the maximal ideal of `𝒪_{Y,y}`.
The two equations characterize the canonical map on both factors. This contracted ideal is
also the kernel of the composite to `κ(y)`, hence the inverse image of the prime in
`κ(x) ⊗[k] K` appearing in Tag 0C4Y. -/
theorem stalkBaseChange_isLocalization
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (p : X ⟶ Spec (.of k))
    (y : (pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})) :
    let Y := (pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})
    let f : Y ⟶ X := pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let g : Y ⟶ Spec (.of K) := pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let a := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ (f y) trivial
    let b := CommRingCat.ofHom (algebraMap k K)
    ∃ φ : pushout a b ⟶ Y.presheaf.stalk y,
      pushout.inl a b ≫ φ = f.stalkMap y ∧
      pushout.inr a b ≫ φ =
        (Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ Y.presheaf.germ ⊤ y trivial ∧
      letI : Algebra (pushout a b : CommRingCat) (Y.presheaf.stalk y) := φ.hom.toAlgebra
      IsLocalization.AtPrime (Y.presheaf.stalk y)
        (Ideal.comap φ.hom (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))) := by
  intro Y f g a b
  let c := (Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ Y.presheaf.germ ⊤ y trivial
  have ha : Spec.map a = X.fromSpecStalk (f y) ≫ p := specMap_stalkStructureMap p (f y)
  have hc : Spec.map c = Y.fromSpecStalk y ≫ g := specMap_stalkStructureMap g y
  have hab : a ≫ f.stalkMap y = b ≫ c := by
    apply Spec.map_injective
    simp only [Spec.map_comp, ha, hc, ← Category.assoc]
    rw [Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, Category.assoc]
    exact congrArg (Y.fromSpecStalk y ≫ ·) pullback.condition
  let φ : pushout a b ⟶ Y.presheaf.stalk y := pushout.desc (f.stalkMap y) c hab
  have hleft : pushout.inl a b ≫ φ = f.stalkMap y := pushout.inl_desc _ _ _
  have hright : pushout.inr a b ≫ φ = c := pushout.inr_desc _ _ _
  refine ⟨φ, hleft, hright, ?_⟩
  let A := pushout a b
  let w : Spec A ⟶ Y := pullback.lift
    (Spec.map (pushout.inl a b) ≫ X.fromSpecStalk (f y))
    (Spec.map (pushout.inr a b)) (by
      rw [Category.assoc, ← ha, ← Spec.map_comp, ← Spec.map_comp, pushout.condition])
  have hwleft : w ≫ f = Spec.map (pushout.inl a b) ≫ X.fromSpecStalk (f y) :=
    pullback.lift_fst _ _ _
  have hwright : w ≫ g = Spec.map (pushout.inr a b) := pullback.lift_snd _ _ _
  have hw : IsPullback w (Spec.map (pushout.inl a b)) f (X.fromSpecStalk (f y)) := by
    apply IsPullback.of_right (h₁₂ := g) (h₂₂ := p) (v₁₃ := Spec.map b) _ hwleft
      (IsPullback.of_hasPullback p (Spec.map b)).flip
    rw [hwright, ← ha]
    exact (isPullback_SpecMap_pushout a b).flip
  have : Flat (X.fromSpecStalk (f y)) := flat_fromSpecStalk X (f y)
  have : Flat w := MorphismProperty.IsStableUnderBaseChange.of_isPullback hw.flip inferInstance
  have : IsPreimmersion w :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hw.flip inferInstance
  have hfac : Spec.map φ ≫ w = Y.fromSpecStalk y := by
    apply pullback.hom_ext
    · rw [Category.assoc, hwleft, ← Category.assoc, ← Spec.map_comp, hleft]
      exact Scheme.SpecMap_stalkMap_fromSpecStalk f
    · rw [Category.assoc, hwright, ← Spec.map_comp, hright]
      exact hc
  exact isLocalization_atPrime_of_SpecMap_comp_eq_fromSpecStalk φ w hfac

end AlgebraicGeometry
