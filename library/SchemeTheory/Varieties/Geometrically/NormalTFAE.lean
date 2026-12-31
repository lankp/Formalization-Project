/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/NormalTFAE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.Normal

/-!
# Characterizations of geometrically normal schemes

Geometric normality of a scheme over a field can be tested on all field extensions, on the finitely
generated ones, on the finite purely inseparable ones, on the perfect closure, or on the rings of
sections over affine opens.

## Main results

* `AlgebraicGeometry.geometricallyNormal_tfae`: six equivalent conditions for geometric normality.
* `AlgebraicGeometry.isNormal_spec_iff`: an affine scheme is normal if and only if its ring is.

## References

* [Stacks Project, Tag 038O](https://stacks.math.columbia.edu/tag/038O)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

/-- A scheme is normal if and only if its local rings are normal rings. -/
lemma isNormal_iff_stalk_isNormalRing (Y : Scheme.{u}) :
    IsNormal Y ↔ ∀ y : Y, IsNormalRing (Y.presheaf.stalk y) :=
  ⟨fun h y ↦ have := h.stalk_normal y; .of_isIntegrallyClosed _,
    fun h ↦ ⟨fun y ↦ (h y).of_isLocalRing.1, fun y ↦ (h y).of_isLocalRing.2⟩⟩

/-- A scheme isomorphic to a normal scheme is normal. -/
lemma isNormal_of_iso {Y Z : Scheme.{u}} (e : Y ≅ Z) [IsNormal Z] : IsNormal Y :=
  (isNormal_iff_stalk_isNormalRing Y).2 fun y ↦
    IsNormalRing.congr (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
      ((isNormal_iff_stalk_isNormalRing Z).mp inferInstance (e.hom y))

/-- The spectrum of a ring is a normal scheme if and only if the ring is normal. -/
lemma isNormal_spec_iff {A : Type u} [CommRing A] :
    IsNormal (Spec (.of A)) ↔ IsNormalRing A := by
  rw [isNormal_iff_stalk_isNormalRing]
  refine ⟨fun h p hp ↦ ?_, fun h x ↦ ?_⟩
  · have : p.IsPrime := hp
    exact (IsNormalRing.congr (Spec.stalkIso (.of A) ⟨p, hp⟩).commRingCatIsoToRingEquiv
      (h ⟨p, hp⟩)).of_isLocalRing
  · have : x.asIdeal.IsPrime := x.2
    exact IsNormalRing.congr (Spec.stalkIso (.of A) x).commRingCatIsoToRingEquiv.symm
      (h.isLocalization x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal))

/-- Let `X` be a scheme over a field `k` and `K` an extension field. The preimage in `X ×ₖ Spec K`
of an affine open `U` of `X` is the spectrum of `Γ(X, U) ⊗ₖ K`. -/
private noncomputable def preimageIsoSpecTensorProduct {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K] (U : X.affineOpens) :
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹ᵁ (U : X.Opens)).toScheme ≅
      Spec (.of (Γ(X, U) ⊗[k] K)) :=
  letI : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have h : U.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) =
      U.1.ι ≫ f := by
    rw [← U.2.isoSpec_hom_fromSpec, Category.assoc]
    exact congrArg (U.2.isoSpec.hom ≫ ·) (U.2.SpecMap_ΓSpecIso_inv_appLE f)
  (isPullback_morphismRestrict (pullback.fst f g) U.1).isoPullback ≪≫
    pullbackRightPullbackFstIso f g U.1.ι ≪≫
    asIso (pullback.map _ _ _ _ U.2.isoSpec.hom (𝟙 _) (𝟙 _) (by simp [h]) (by simp [g])) ≪≫
    pullbackSpecIso k Γ(X, U) K

/-- The base change of `X` to a field extension `K` of `k` is normal if and only if `K ⊗ₖ Γ(X, U)`
is a normal ring for every affine open `U` of `X`. -/
private lemma isNormal_pullback_iff_affineSections (k : Type u) [Field k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K] :
    IsNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔
      ∀ U : X.affineOpens,
        letI : Algebra k Γ(X, U.1) :=
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra;
        IsNormalRing (K ⊗[k] Γ(X, U.1)) := by
  let Y := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let fst := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  refine ⟨fun h U ↦ ?_, fun h ↦ ?_⟩
  · let : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    have : IsNormal Y := h
    have : IsNormal (fst ⁻¹ᵁ (U : X.Opens)).toScheme := isNormal_open _
    exact IsNormalRing.congr (Algebra.TensorProduct.comm k Γ(X, U.1) K).toRingEquiv
      (isNormal_spec_iff.mp (isNormal_of_iso (preimageIsoSpecTensorProduct f K U).symm))
  · apply ((isNormal_tfae Y).out 4 1).mp
    refine ⟨X.affineOpens, fun U ↦ fst ⁻¹ᵁ (U : X.Opens),
      fst.iSup_preimage_eq_top (iSup_affineOpens_eq_top X), fun U ↦ ?_⟩
    let : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    have : IsNormal (Spec (.of (Γ(X, U.1) ⊗[k] K))) := isNormal_spec_iff.mpr <|
      IsNormalRing.congr (Algebra.TensorProduct.comm k K Γ(X, U.1)).toRingEquiv (h U)
    exact isNormal_of_iso (preimageIsoSpecTensorProduct f K U)

/-- An algebra over a field is geometrically normal if and only if its base change along every
finite purely inseparable extension is normal, if and only if its base change to the perfect closure
is. -/
private lemma isGeometricallyNormal_tfae_perfectClosure
    (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    [Algebra.IsGeometricallyNormal k A,
      ∀ (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] [IsPurelyInseparable k K],
        IsNormalRing (K ⊗[k] A),
      IsNormalRing (perfectClosure k (AlgebraicClosure k) ⊗[k] A)].TFAE := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  have : ExpChar (AlgebraicClosure k) p :=
    expChar_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  have : ExpChar (perfectClosure k (AlgebraicClosure k)) p :=
    expChar_of_injective_algebraMap
      (algebraMap k (perfectClosure k (AlgebraicClosure k))).injective p
  have : IsPerfectClosure (algebraMap k (perfectClosure k (AlgebraicClosure k))) p :=
    IsPurelyInseparable.isPRadical k (perfectClosure k (AlgebraicClosure k)) p
  have h := Algebra.isNormalRing_tensorProduct_tfae k p A (perfectClosure k (AlgebraicClosure k))
  tfae_have 1 → 2 := fun hA K ↦ hA.isNormalRing_tensorProduct K
  tfae_have 1 → 3 := fun hA ↦ hA.isNormalRing_tensorProduct _
  tfae_have 2 → 1 := fun hA ↦ ⟨(h.out 3 1).mp hA⟩
  tfae_have 3 → 1 := fun hA ↦ ⟨(h.out 4 1).mp hA⟩
  tfae_finish

/-- A scheme over a field `k` is geometrically normal if and only if its base changes to all field
extensions of `k` are normal, equivalently to the finitely generated ones, to the finite purely
inseparable ones, or to the perfect closure of `k`, equivalently if the rings of sections over its
affine opens are geometrically normal over `k`. -/
@[stacks 038O]
theorem geometricallyNormal_tfae
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    let geometricallyNormalSections := fun U : X.Opens ↦
      letI : Algebra k Γ(X, U) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
      Algebra.IsGeometricallyNormal k Γ(X, U)
    List.TFAE
      [ IsGeometricallyNormal f,
        ∀ (k' : Type u) [Field k'] [Algebra k k'],
          IsNormal (pullback f (Spec.map (ofHom (algebraMap k k')))),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [Algebra.EssFiniteType k k'],
          IsNormal (pullback f (Spec.map (ofHom (algebraMap k k')))),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [Module.Finite k k']
          [IsPurelyInseparable k k'],
          IsNormal (pullback f (Spec.map (ofHom (algebraMap k k')))),
        ∀ U : X.affineOpens, geometricallyNormalSections U.1,
        IsNormal (pullback f (Spec.map
          (ofHom (algebraMap k (perfectClosure k (AlgebraicClosure k)))))) ] := by
  tfae_have 1 → 2 := fun h K _ _ ↦ (isNormal_iff_stalk_isNormalRing _).2 fun y ↦ h _ K y rfl
  tfae_have 2 → 1 := fun h _ K _ _ y _ ↦ (isNormal_iff_stalk_isNormalRing _).mp (h K) y
  tfae_have 2 → 3 := fun h K ↦ h K
  tfae_have 3 → 4 := fun h K ↦ h K
  tfae_have 4 → 5 := by
    intro h U
    let : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    apply ((isGeometricallyNormal_tfae_perfectClosure k Γ(X, U.1)).out 2 1).mp
    exact fun K _ _ _ _ ↦ (isNormal_pullback_iff_affineSections k X f K).mp (h K) U
  tfae_have 5 → 2 := by
    intro h K _ _
    exact (isNormal_pullback_iff_affineSections k X f K).2 fun U ↦
      Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct (self := h U) K
  tfae_have 2 → 6 := fun h ↦ h _
  tfae_have 6 → 5 := by
    intro h U
    let : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    exact ((isGeometricallyNormal_tfae_perfectClosure k Γ(X, U.1)).out 3 1).mp
      ((isNormal_pullback_iff_affineSections k X f _).mp h U)
  tfae_finish

end AlgebraicGeometry

end
