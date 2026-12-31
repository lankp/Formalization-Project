/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pullback/StalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Flat.Localization
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# The local rings of a fibre product over an affine base

Let `A → B` be a homomorphism of commutative rings, `X` a scheme over `Spec A`, and `w` a point of
`W = X ×_{Spec A} Spec B` with image `x` in `X`. The local ring of `W` at `w` is the localization of
`𝒪_{X, x} ⊗[A] B` at a prime ideal.

## Main results

* `AlgebraicGeometry.exists_isLocalization_atPrime_stalk_tensorProduct`: the local ring at `w` is a
  localization of `𝒪_{X, x} ⊗[A] B`.
* `AlgebraicGeometry.specMap_stalkStructureMap`: the morphism of spectra given by the structure map
  `A → 𝒪_{X, x}`.

## References

* [Stacks Project, Tag 0C4Y](https://stacks.math.columbia.edu/tag/0C4Y), for a field extension
  `A → B` -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- For a morphism `f : X ⟶ Spec R` and a point `x` of `X`, the ring map `R → 𝒪_{X, x}` gives the
composite of `Spec 𝒪_{X, x} ⟶ X` with `f` on spectra. -/
lemma specMap_stalkStructureMap {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) (x : X) :
    Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial) =
      X.fromSpecStalk x ≫ f := by
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ]
  simp only [Category.assoc]
  rw [← Scheme.toSpecΓ_naturality_assoc]
  simp only [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Let `v : Y ⟶ W` be a flat preimmersion and `g : Spec 𝒪_{W, w} ⟶ Y` a morphism such that `g ≫ v`
is the canonical morphism. Then `g` identifies the local ring of `Y` at the image of the closed
point with `𝒪_{W, w}`. -/
lemma isIso_stalkClosedPointTo_of_comp_eq_fromSpecStalk {W Y : Scheme.{u}} {w : W}
    (g : Spec (W.presheaf.stalk w) ⟶ Y) (v : Y ⟶ W) [Flat v] [IsPreimmersion v]
    (h : g ≫ v = W.fromSpecStalk w) : IsIso (Scheme.stalkClosedPointTo g) := by
  have hgv : IsIso (Scheme.stalkClosedPointTo (g ≫ v)) := by
    rw [h, Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  rw [Scheme.stalkClosedPointTo_comp] at hgv
  exact (@isIso_comp_left_iff _ _ _ _ _ _ _ (isIso_stalkMap_of_flat_isPreimmersion v _)).mp hgv

/-- Let `Φ : P ⟶ R` be a ring map to a local ring that identifies the local ring of `Spec P` at the
image of the closed point with `R`. Then `R` is the localization of `P` at the preimage of its
maximal ideal. -/
lemma isLocalization_atPrime_of_isIso_stalkClosedPointTo {P R : CommRingCat.{u}}
    [IsLocalRing R] (Φ : P ⟶ R) [IsIso (Scheme.stalkClosedPointTo (Spec.map Φ))] :
    letI := Φ.hom.toAlgebra
    IsLocalization.AtPrime R (Ideal.comap Φ.hom (IsLocalRing.maximalIdeal R)) := by
  let q : Spec P := Spec.map Φ (IsLocalRing.closedPoint R)
  let ρ : (Spec P).presheaf.stalk q ⟶ R := Scheme.stalkClosedPointTo (Spec.map Φ)
  have : IsIso ρ := ‹_›
  let : Algebra P ((Spec P).presheaf.stalk q) := StructureSheaf.stalkAlgebra P q
  have hmap : CommRingCat.ofHom (algebraMap P ((Spec P).presheaf.stalk q)) ≫ ρ = Φ := by
    change ((Scheme.ΓSpecIso P).inv ≫ (Spec P).presheaf.germ ⊤ q trivial) ≫ ρ = Φ
    rw [Category.assoc, Scheme.germ_stalkClosedPointTo_Spec]
    simp
  let : Algebra P R := Φ.hom.toAlgebra
  let ae : ((Spec P).presheaf.stalk q : Type u) ≃ₐ[P] R :=
    AlgEquiv.ofRingEquiv (f := (asIso ρ).commRingCatIsoToRingEquiv)
      (fun r ↦ DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hmap) r)
  have : q.asIdeal.IsPrime := q.2
  have : IsLocalization.AtPrime ((Spec P).presheaf.stalk q) q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk P q
  exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl ae

/-- Let `P` be the pushout of `R → 𝒪_{X, x}` and `b : R ⟶ S`. The morphism from `Spec P` to the base
change of `X` along `b` is a flat preimmersion. -/
private lemma exists_flat_isPreimmersion_of_isPushout {R S P : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) (x : X) {a : R ⟶ X.presheaf.stalk x} {b : R ⟶ S}
    {il : X.presheaf.stalk x ⟶ P} {ir : S ⟶ P} (ha : Spec.map a = X.fromSpecStalk x ≫ f)
    (hpo : IsPushout a b il ir) :
    ∃ v : Spec P ⟶ pullback f (Spec.map b),
      v ≫ pullback.fst f (Spec.map b) = Spec.map il ≫ X.fromSpecStalk x ∧
      v ≫ pullback.snd f (Spec.map b) = Spec.map ir ∧ Flat v ∧ IsPreimmersion v := by
  let v : Spec P ⟶ pullback f (Spec.map b) := pullback.lift
    (Spec.map il ≫ X.fromSpecStalk x) (Spec.map ir) (by
      rw [Category.assoc, ← ha, ← Spec.map_comp, ← Spec.map_comp, hpo.w])
  have hvleft : v ≫ pullback.fst f (Spec.map b) = Spec.map il ≫ X.fromSpecStalk x :=
    pullback.lift_fst _ _ _
  have hvright : v ≫ pullback.snd f (Spec.map b) = Spec.map ir := pullback.lift_snd _ _ _
  have hv : IsPullback v (Spec.map il) (pullback.fst f (Spec.map b)) (X.fromSpecStalk x) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f (Spec.map b)) (h₂₂ := f)
      (v₁₃ := Spec.map b) ?_ hvleft (IsPullback.of_hasPullback f (Spec.map b)).flip
    rw [hvright, ← ha]
    exact (isPullback_SpecMap_of_isPushout a b il ir hpo).flip
  exact ⟨v, hvleft, hvright,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hv.flip (flat_fromSpecStalk X x),
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hv.flip inferInstance⟩

/-- Let `A → B` be a homomorphism of commutative rings, `f : X ⟶ Spec A` a morphism, and `w` a point
of `W = X ×_{Spec A} Spec B` with projections `pr` and `sn`. There is a ring homomorphism
`ψ : 𝒪_{X, pr w} ⊗[A] B → 𝒪_{W, w}`, given by `pr` on the first factor and by `sn` on the second,
that makes `𝒪_{W, w}` the localization of `𝒪_{X, pr w} ⊗[A] B` at the preimage of its maximal ideal.
-/
theorem exists_isLocalization_atPrime_stalk_tensorProduct
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A))
    (w : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A B))) : Scheme.{u})) :
    let W := (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A B))) : Scheme.{u})
    let pr : W ⟶ X := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    let sn : W ⟶ Spec (.of B) := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    letI : Algebra A (X.presheaf.stalk (pr w)) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ (pr w) trivial).hom.toAlgebra
    ∃ ψ : X.presheaf.stalk (pr w) ⊗[A] B →+* W.presheaf.stalk w,
      ψ.comp Algebra.TensorProduct.includeLeftRingHom = (pr.stalkMap w).hom ∧
      ψ.comp Algebra.TensorProduct.includeRight.toRingHom =
        ((Scheme.ΓSpecIso (.of B)).inv ≫ sn.appTop ≫ W.presheaf.germ ⊤ w trivial).hom ∧
      letI : Algebra (X.presheaf.stalk (pr w) ⊗[A] B) (W.presheaf.stalk w) := ψ.toAlgebra
      IsLocalization.AtPrime (W.presheaf.stalk w)
        (Ideal.comap ψ (IsLocalRing.maximalIdeal (W.presheaf.stalk w))) := by
  let b : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let W := (pullback f (Spec.map b) : Scheme.{u})
  let pr : W ⟶ X := pullback.fst f (Spec.map b)
  let sn : W ⟶ Spec (.of B) := pullback.snd f (Spec.map b)
  let a : CommRingCat.of A ⟶ X.presheaf.stalk (pr w) :=
    (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (pr w) trivial
  let c : CommRingCat.of B ⟶ W.presheaf.stalk w :=
    (Scheme.ΓSpecIso (.of B)).inv ≫ sn.appTop ≫ W.presheaf.germ ⊤ w trivial
  let : Algebra A (X.presheaf.stalk (pr w)) := a.hom.toAlgebra
  have hpo := CommRingCat.isPushout_tensorProduct A (X.presheaf.stalk (pr w)) B
  have ha : Spec.map a = X.fromSpecStalk (pr w) ≫ f := specMap_stalkStructureMap f (pr w)
  have hc : Spec.map c = W.fromSpecStalk w ≫ sn := specMap_stalkStructureMap sn w
  have hab : a ≫ pr.stalkMap w = b ≫ c := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, Spec.map_comp, hc,
      Category.assoc]
    exact congrArg (W.fromSpecStalk w ≫ ·) pullback.condition
  let Φ : .of (_ ⊗[A] B) ⟶ W.presheaf.stalk w := hpo.desc (pr.stalkMap w) c hab
  have hleft : _ ≫ Φ = pr.stalkMap w := hpo.inl_desc _ _ _
  have hright : _ ≫ Φ = c := hpo.inr_desc _ _ _
  refine ⟨Φ.hom, congrArg (·.hom) hleft, congrArg (·.hom) hright, ?_⟩
  obtain ⟨v, hvleft, hvright, _, _⟩ :=
    exists_flat_isPreimmersion_of_isPushout f (pr w) (b := b) ha hpo
  have hfac : Spec.map Φ ≫ v = W.fromSpecStalk w := by
    apply pullback.hom_ext
    · rw [Category.assoc, hvleft, ← Category.assoc, ← Spec.map_comp, hleft,
        Scheme.SpecMap_stalkMap_fromSpecStalk]
    · rw [Category.assoc, hvright, ← Spec.map_comp, hright, hc]
  have := isIso_stalkClosedPointTo_of_comp_eq_fromSpecStalk _ v hfac
  exact isLocalization_atPrime_of_isIso_stalkClosedPointTo Φ

end AlgebraicGeometry

end
