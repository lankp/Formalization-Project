/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/AffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Varieties.Pullback.StalkTensor

/-!
# Local rings of a base change of the ground field

## Main results

* `AlgebraicGeometry.stalkBaseChange_isLocalization`: let `X` be a scheme over a field `k`, `K` a
  field extension of `k`, and `y` a point of `X ×[k] K` over `x`.  Then the local ring at `y` is the
  localization of `𝒪_{X, x} ⊗[k] K` at a prime.

## References

* [Stacks Project, Tag 0C4Y](https://stacks.math.columbia.edu/tag/0C4Y)
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- Let `w : Spec A ⟶ Y` be a flat preimmersion through which `Spec 𝒪_{Y, y} ⟶ Y` factors.  Then
`𝒪_{Y, y}` is the localization of `A` at the inverse image of its maximal ideal. -/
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
    AlgEquiv.ofRingEquiv (f := e) (fun r ↦ DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hmap) r)
  have : q.asIdeal.IsPrime := q.2
  have : IsLocalization.AtPrime ((Spec A).presheaf.stalk q) q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A q
  exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl ae

/-- Let `a : k ⟶ 𝒪_{X, x}` be the structure map of a scheme `X` over `k`.  The base change to `X
×[k] K` of the morphism `Spec 𝒪_{X, x} ⟶ X` is a flat preimmersion of the spectrum of `𝒪_{X, x} ⊗[k]
K`. -/
private lemma exists_flat_isPreimmersion_pushout
    (k K : Type u) [Field k] [Field K] [Algebra k K] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (x : X)
    (a : CommRingCat.of k ⟶ X.presheaf.stalk x) (ha : Spec.map a = X.fromSpecStalk x ≫ p) :
    ∃ w : Spec (pushout a (CommRingCat.ofHom (algebraMap k K))) ⟶
        pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))),
      w ≫ pullback.fst _ _ = Spec.map (pushout.inl _ _) ≫ X.fromSpecStalk x ∧
        w ≫ pullback.snd _ _ = Spec.map (pushout.inr _ _) ∧ Flat w ∧ IsPreimmersion w := by
  let b := CommRingCat.ofHom (algebraMap k K)
  let w : Spec (pushout a b) ⟶ pullback p (Spec.map b) := pullback.lift
    (Spec.map (pushout.inl a b) ≫ X.fromSpecStalk x) (Spec.map (pushout.inr a b)) (by
      rw [Category.assoc, ← ha, ← Spec.map_comp, ← Spec.map_comp, pushout.condition])
  have hwf : w ≫ pullback.fst _ _ = Spec.map (pushout.inl a b) ≫ X.fromSpecStalk x :=
    pullback.lift_fst _ _ _
  have hwg : w ≫ pullback.snd _ _ = Spec.map (pushout.inr a b) := pullback.lift_snd _ _ _
  have hw : IsPullback w (Spec.map (pushout.inl a b)) (pullback.fst p (Spec.map b))
      (X.fromSpecStalk x) := by
    apply IsPullback.of_right (h₁₂ := pullback.snd p (Spec.map b)) (h₂₂ := p) (v₁₃ := Spec.map b)
      _ hwf (IsPullback.of_hasPullback p (Spec.map b)).flip
    rw [hwg, ← ha]
    exact (isPullback_SpecMap_pushout a b).flip
  have : Flat (X.fromSpecStalk x) := flat_fromSpecStalk X x
  exact ⟨w, hwf, hwg, MorphismProperty.IsStableUnderBaseChange.of_isPullback hw.flip inferInstance,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hw.flip inferInstance⟩

/-- Let `Y` be the base change of a scheme `X` over `k` to a field extension `K`, and let `y` be a
point of `Y` over `x`.  Then the canonical map `𝒪_{X, x} ⊗[k] K → 𝒪_{Y, y}`, written with a pushout,
is the localization at the inverse image of the maximal ideal. -/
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
  obtain ⟨w, hwf, hwg, _, _⟩ := exists_flat_isPreimmersion_pushout k K X p (f y) a ha
  refine ⟨pushout.desc (f.stalkMap y) c hab, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _,
    isLocalization_atPrime_of_SpecMap_comp_eq_fromSpecStalk _ w ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hwf, ← Category.assoc, ← Spec.map_comp, pushout.inl_desc]
    exact Scheme.SpecMap_stalkMap_fromSpecStalk f
  · rw [Category.assoc, hwg, ← Spec.map_comp, pushout.inr_desc]
    exact hc

end AlgebraicGeometry
