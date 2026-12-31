/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NagataNormalization/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteType.LocallyNoetherian
public import SchemeTheory.Varieties.NormalizationMono.Basic
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.Varieties.Curve.Normalization
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure

/-!
# Finiteness of the normalization over a Nagata scheme

## Main results

* `AlgebraicGeometry.isFinite_fromNormalization`: let `f : X ⟶ S` be quasi-compact and
  quasi-separated with `X` reduced and `S` Nagata. If quasi-compact opens of `X` have finitely many
  irreducible components and the residue fields at the generic points are finitely generated over
  those of `S`, then the normalization of `S` in `X` is finite over `S`.
* `AlgebraicGeometry.Scheme.isFinite_normalization`: the normalization of a Nagata scheme is finite.

## References

* [Stacks Project, Tag 0AVK](https://stacks.math.columbia.edu/tag/0AVK)
* [Stacks Project, Tag 035S](https://stacks.math.columbia.edu/tag/035S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- If the integral closure of `Γ(Y, U)` in `Γ(X, f⁻¹U)` is finite for every affine open `U` of `Y`,
then the normalization of `Y` in `X` is finite over `Y`. -/
theorem isFinite_fromNormalization_of_module_finite
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (H : ∀ U : Y.affineOpens, letI := (f.app U.1).hom.toAlgebra
      Module.Finite Γ(Y, U.1) (integralClosure Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))) :
    IsFinite f.fromNormalization := by
  rw [isFinite_iff]
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  let := (f.app U).hom.toAlgebra
  rw [f.fromNormalization_app hU, CommRingCat.hom_comp]
  exact RingHom.Finite.comp
    (RingHom.Finite.of_surjective _
      ((ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).2))
    (RingHom.finite_algebraMap.mpr (H ⟨U, hU⟩))

/-- A function on an open of a reduced scheme that vanishes at the generic points is zero. -/
private theorem eq_zero_of_evaluation_genericPoints_eq_zero {X : Scheme.{u}} [IsReduced X]
    {U : X.Opens} (s : Γ(X, U))
    (hs : ∀ (η : genericPoints X) (hη : η.1 ∈ U), X.evaluation U η.1 hη s = 0) :
    s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s ((Opens.not_nonempty_iff_eq_bot _).mp fun h ↦ ?_)
  obtain ⟨η, hηs, hη⟩ := (dense_iff_closure_eq.mpr genericPoints.closure).inter_open_nonempty _
    (X.basicOpen s).isOpen h
  exact (X.evaluation_eq_zero_iff_notMem_basicOpen η (X.basicOpen_le s hηs) s).mp
    (hs ⟨η, hη⟩ (X.basicOpen_le s hηs)) hηs

/-- For a point `x` of an affine open `U`, the residue field `κ(x)` is essentially of finite type
over `Γ(X, U)`. -/
private theorem essFiniteType_evaluation {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (X.evaluation U x hx).hom.EssFiniteType := by
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have hg : (X.presheaf.germ U x hx).hom.EssFiniteType :=
    Algebra.EssFiniteType.of_isLocalization (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  exact hg.comp (RingHom.FiniteType.of_surjective _ (X.residue_surjective x)).essFiniteType

/-- If `κ(x)` is essentially of finite type over `κ(f x)`, then it is a finitely generated field
extension. -/
private theorem fg_top_of_essFiniteType_residueFieldMap {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (h : (f.residueFieldMap x).hom.EssFiniteType) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    (⊤ : IntermediateField (S.residueField (f x)) (X.residueField x)).FG := by
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (S.residueField (f x)) (X.residueField x) := by
    rwa [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
  exact IntermediateField.fg_top _ _

/-- Let `U` be an affine open of `S` with Nagata ring and `x` a point of `f⁻¹U` such that `κ(x)` is
finitely generated over `κ(f x)`. The integral closure of `Γ(S, U)` in `κ(x)` is finite. -/
private theorem finite_integralClosure_residueField {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens}
    (hU : IsAffineOpen U) (hR : IsNagataRing Γ(S, U)) (x : X) (hx : x ∈ f ⁻¹ᵁ U)
    (hκ : letI := (f.residueFieldMap x).hom.toAlgebra
      (⊤ : IntermediateField (S.residueField (f x)) (X.residueField x)).FG) :
    letI : Algebra Γ(S, U) (X.residueField x) :=
      ((X.evaluation (f ⁻¹ᵁ U) x hx).hom.comp (f.app U).hom).toAlgebra
    Module.Finite Γ(S, U) (integralClosure Γ(S, U) (X.residueField x)) := by
  let : Algebra Γ(S, U) (X.residueField x) :=
    ((X.evaluation (f ⁻¹ᵁ U) x hx).hom.comp (f.app U).hom).toAlgebra
  have : IsNoetherianRing Γ(S, U) := hR.1
  have : Algebra.EssFiniteType Γ(S, U) (X.residueField x) := by
    change ((X.evaluation (f ⁻¹ᵁ U) x hx).hom.comp (f.app U).hom).EssFiniteType
    rw [← CommRingCat.hom_comp, ← Scheme.evaluation_naturality f x hx]
    let := (f.residueFieldMap x).hom.toAlgebra
    exact (essFiniteType_evaluation hU (f x) hx).comp (IntermediateField.fg_top_iff.mp hκ)
  exact IsIntegralClosure.finite_of_essFiniteType_of_isReduced (S := X.residueField x) hR.2

/-- Let `f : X ⟶ S` be quasi-compact and quasi-separated with `X` reduced and `S` Nagata. If
quasi-compact opens of `X` have finitely many irreducible components and `κ(x)` is finitely
generated over `κ(f x)` for the generic points `x` of `X`, then the normalization of `S` in `X` is
finite over `S` ([Stacks, Tag 0AVK]). -/
@[stacks 0AVK]
theorem isFinite_fromNormalization
    {X S : Scheme.{u}} (f : X ⟶ S) (hS : IsNagataScheme S)
    [QuasiCompact f] [QuasiSeparated f] [IsReduced X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (hκ : ∀ x : genericPoints X,
      letI := (f.residueFieldMap x.1).hom.toAlgebra
      (⊤ : IntermediateField (S.residueField (f x.1)) (X.residueField x.1)).FG) :
    IsFinite f.fromNormalization := by
  refine isFinite_fromNormalization_of_module_finite f fun U ↦ ?_
  let := (f.app U.1).hom.toAlgebra
  have hR : IsNagataRing Γ(S, U.1) := hS.isNagataRing_sections U
  have : IsNoetherianRing Γ(S, U.1) := hR.1
  let I := {η : genericPoints X // η.1 ∈ f ⁻¹ᵁ U.1}
  have : Finite (genericPoints ((f ⁻¹ᵁ U.1 : X.Opens) : Set X)) :=
    (genericPoints.finite (hX _ (f.isCompact_preimage U.2.isCompact))).to_subtype
  have : Finite I :=
    Finite.of_injective (Scheme.genericPointsInOpenEquiv X (f ⁻¹ᵁ U.1))
      (Scheme.genericPointsInOpenEquiv X (f ⁻¹ᵁ U.1)).injective
  let : ∀ η : I, Algebra Γ(S, U.1) (X.residueField η.1.1) := fun η ↦
    ((X.evaluation (f ⁻¹ᵁ U.1) η.1.1 η.2).hom.comp (f.app U.1).hom).toAlgebra
  let φ (η : I) : Γ(X, f ⁻¹ᵁ U.1) →ₐ[Γ(S, U.1)] X.residueField η.1.1 :=
    { __ := (X.evaluation (f ⁻¹ᵁ U.1) η.1.1 η.2).hom
      commutes' := fun _ ↦ rfl }
  have : Module.Finite Γ(S, U.1)
      (∀ η : I, integralClosure Γ(S, U.1) (X.residueField η.1.1)) :=
    Module.Finite.pi (h := fun η ↦
      finite_integralClosure_residueField f U.2 hR η.1.1 η.2 (hκ η.1))
  refine Module.Finite.of_injective
    (LinearMap.pi fun η : I ↦ (φ η).mapIntegralClosure.toLinearMap) fun a b hab ↦
      Subtype.ext (sub_eq_zero.mp (eq_zero_of_evaluation_genericPoints_eq_zero _ fun η hη ↦ ?_))
  simpa [φ, map_sub, sub_eq_zero] using congrArg Subtype.val (congrFun hab (⟨η, hη⟩ : I))

namespace Scheme

/-- The normalization of a Nagata scheme whose quasi-compact opens have finitely many irreducible
components is finite. -/
theorem isFinite_normalization {X : Scheme.{u}} (hNagata : IsNagataScheme X)
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsFinite (X.normalization hX) := by
  let f := fromGenericPointResidueFields X
  let : QuasiCompact f := quasiCompactFromGenericPointResidueFields X hX
  let : QuasiSeparated f := quasiSeparatedFromGenericPointResidueFields X
  change IsFinite f.fromNormalization
  refine isFinite_fromNormalization f hNagata
    (genericPointResidueSpectrum_finite_irreducibleComponents X) fun x ↦ ?_
  exact fg_top_of_essFiniteType_residueFieldMap f x.1 (RingHom.FiniteType.of_surjective _
    (AlgebraicGeometry.surjective_residueFieldMap_of_surjectiveOnStalks f x.1)).essFiniteType

end Scheme

/-! ### The normalization of a locally algebraic scheme over a field -/

/-- **Stacks Project, Tag 0BXR part (1), finiteness.** The normalization morphism of a scheme
locally of finite type over a field is finite.

The tag is withheld: part (1) also asserts that the normalization is a disjoint union of normal
irreducible locally algebraic schemes, which is not proved here. -/
theorem isFinite_normalizationOverField (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    IsFinite (normalizationOverField k p) :=
  Scheme.isFinite_normalization (isNagataScheme_of_locallyOfFiniteType_over_field k p)
    (finite_irreducibleComponents_of_locallyOfFiniteType k p)

end AlgebraicGeometry
