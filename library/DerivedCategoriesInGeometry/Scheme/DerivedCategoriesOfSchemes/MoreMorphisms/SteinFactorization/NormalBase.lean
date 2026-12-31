/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/NormalBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.ConnectedFibres
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import SchemeTheory.EtaleMorphismsOfSchemes.ResidueFieldOfFibre
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueFieldOfSpec
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.StructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Normalization.BirationalIsIso
public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeGenericPoints
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.PropertiesOfSchemes.QuasiAffine

/-!
# The Stein factorization of a proper morphism to a normal scheme

Let `f : X ⟶ S` be a proper morphism from a reduced scheme to a normal integral scheme with generic
point `ξ`.  Assume that the generic points of the irreducible components of `X` map to `ξ` and that
`H⁰(X_ξ, 𝒪) = κ(ξ)`.  Then the second factor `S' ⟶ S` of the Stein factorization is birational,
hence an isomorphism, and `f` has geometrically connected fibres ([Stacks, Tag 0AY8]).

## Main results

* `DCAG.SteinFactorization.isIso_fromNormalization_of_isIso_appTop`: `S' ⟶ S` is an isomorphism if
  `S` is affine and `Γ(S, 𝒪) = Γ(X, 𝒪)`.
* `DCAG.SteinFactorization.isIso_fiberToSpecResidueField_fromNormalization_genericPoint`: the fibre
  of `S' ⟶ S` over `ξ` is `Spec κ(ξ)`.
* `DCAG.SteinFactorization.isIso_fromNormalization_of_isNormal`: `S' ⟶ S` is an isomorphism.
* `DCAG.SteinFactorization.geometricallyConnected_of_isNormal`: `f` has geometrically connected
  fibres.

## Implementation notes

The condition `H⁰(X_ξ, 𝒪) = κ(ξ)` means that the ring map `κ(ξ) ⟶ Γ(X_ξ, 𝒪)` is an isomorphism.  The
set `genericPoints X` consists of the generic points of the irreducible components of `X`.

## References

* [Stacks Project, Tag 0AY8](https://stacks.math.columbia.edu/tag/0AY8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.SteinFactorization

open DCAG.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The structure morphism of a fibre is the second projection of the pullback. -/
private theorem fiberToSpecResidueField_eq_pullback_snd {A B : Scheme.{u}} (h : A ⟶ B) (b : B) :
    h.fiberToSpecResidueField b = pullback.snd h (B.fromSpecResidueField b) :=
  rfl

/-- The morphism `Spec κ(ξ) ⟶ S` from the generic point `ξ` of an integral scheme is flat. -/
private theorem flat_fromSpecResidueField_genericPoint (S : Scheme.{u}) [IsIntegral S] :
    Flat (S.fromSpecResidueField (genericPoint S)) :=
  have : IsIso (S.residue (genericPoint S)) := AlgebraicGeometry.isIso_residue_genericPoint S
  flat_fromSpecResidueField_of_isIso_residue (genericPoint S)

/-- The second factor of the Stein factorization of a proper morphism `h : X ⟶ T` to an affine
scheme is an isomorphism if `Γ(T, 𝒪) ⟶ Γ(X, 𝒪)` is. -/
theorem isIso_fromNormalization_of_isIso_appTop {T : Scheme.{u}} (h : X ⟶ T) [IsProper h]
    [IsAffine T] (hΓ : IsIso h.appTop) : IsIso h.fromNormalization := by
  have : IsIso h.toNormalization.appTop := by
    have h₀ := Scheme.Hom.isIso_toNormalization_app h (isAffineOpen_top T)
    change IsIso (h.toNormalization.app ⊤)
    rwa [Scheme.Hom.preimage_top] at h₀
  have : IsIso (h.fromNormalization.appTop ≫ h.toNormalization.appTop) := by
    rw [← Scheme.Hom.comp_appTop, Scheme.Hom.toNormalization_fromNormalization]
    exact hΓ
  have : IsIso h.fromNormalization.appTop :=
    IsIso.of_isIso_comp_right _ h.toNormalization.appTop
  exact isIso_of_isAffine_of_isIso_appTop h.fromNormalization inferInstance

/-- Let `f : X ⟶ S` be a proper morphism to an integral scheme with generic point `ξ` and
`H⁰(X_ξ, 𝒪) = κ(ξ)`.  The fibre over `ξ` of the second factor of the Stein factorization of `f` is
`Spec κ(ξ)`. -/
theorem isIso_fiberToSpecResidueField_fromNormalization_genericPoint (f : X ⟶ S)
    [IsProper f] [IsIntegral S]
    (hΓ : IsIso (f.fiberToSpecResidueField (genericPoint S)).appTop) :
    IsIso (f.fromNormalization.fiberToSpecResidueField (genericPoint S)) := by
  rw [fiberToSpecResidueField_eq_pullback_snd] at hΓ ⊢
  have := flat_fromSpecResidueField_genericPoint S
  have hbase :
      IsIso (pullback.snd f (S.fromSpecResidueField (genericPoint S))).fromNormalization :=
    isIso_fromNormalization_of_isIso_appTop _ hΓ
  have : IsIso (f.normalizationPullback (S.fromSpecResidueField (genericPoint S))) :=
    isIso_normalizationPullback f (S.fromSpecResidueField (genericPoint S))
  have : IsIso (f.normalizationPullback (S.fromSpecResidueField (genericPoint S)) ≫
      pullback.snd f.fromNormalization (S.fromSpecResidueField (genericPoint S))) := by
    rw [Scheme.Hom.normalizationPullback_snd]
    exact hbase
  exact IsIso.of_isIso_comp_left
    (f.normalizationPullback (S.fromSpecResidueField (genericPoint S))) _

/-- A morphism whose fibre over `b` is `Spec κ(b)` has at most one point over `b`. -/
private theorem subsingleton_preimage_of_isIso_fiberToSpecResidueField {A B : Scheme.{u}}
    (h : A ⟶ B) (b : B) (hb : IsIso (h.fiberToSpecResidueField b)) :
    (h ⁻¹' {b}).Subsingleton := by
  have : Subsingleton (h.fiber b) :=
    (Scheme.homeoOfIso (asIso (h.fiberToSpecResidueField b))).injective.subsingleton
  have : Subsingleton (h ⁻¹' {b}) := (h.fiberHomeo b).symm.injective.subsingleton
  exact Set.subsingleton_coe _ |>.mp this

/-- A scheme with a morphism whose fibre over some `b` is `Spec κ(b)` is nonempty. -/
private theorem nonempty_of_isIso_fiberToSpecResidueField {A B : Scheme.{u}} (h : A ⟶ B) (b : B)
    (hb : IsIso (h.fiberToSpecResidueField b)) : Nonempty A :=
  ⟨h.fiberι b ((asIso (h.fiberToSpecResidueField b)).inv
    (IsLocalRing.closedPoint (B.residueField b)))⟩

/-- A nonempty reduced scheme with at most one generic point of an irreducible component is
integral. -/
private theorem isIntegral_of_subsingleton_genericPoints (A : Scheme.{u}) [Nonempty A]
    [IsReduced A] (h : (genericPoints A).Subsingleton) : IsIntegral A := by
  obtain ⟨w⟩ := ‹Nonempty A›
  have hw := (genericPoints.ofComponent (⟨irreducibleComponent w,
    irreducibleComponent_mem_irreducibleComponents w⟩ : irreducibleComponents A)).2
  have : IrreducibleSpace A := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← genericPoints.closure,
      h.eq_singleton_of_mem hw]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced A

/-- The second factor of the Stein factorization of `f : X ⟶ S` maps generic points of irreducible
components to `b` if `f` does. -/
private theorem fromNormalization_apply_of_mem_genericPoints (f : X ⟶ S) [IsProper f] {b : S}
    (hgen : ∀ x : X, x ∈ genericPoints X → f x = b) {z : f.normalization}
    (hz : z ∈ genericPoints f.normalization) : f.fromNormalization z = b := by
  obtain ⟨y, T, hT, hyT, hy⟩ :=
    AlgebraicGeometry.exists_genericPoint_irreducibleComponent_mapping_to f
      (x := z) (Z := closure {z}) hz rfl
  have hyg : y ∈ genericPoints X := by
    change closure {y} ∈ irreducibleComponents X
    rw [hyT]
    exact hT
  rw [← hy, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
  exact hgen y hyg

/-- A morphism of integral schemes that maps the generic point `η` to the generic point `ξ` and
whose fibre over `ξ` is `Spec κ(ξ)` is an isomorphism on the local rings at `η`. -/
private theorem isIso_stalkMap_genericPoint {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (h : A ⟶ B) (hη : h (genericPoint A) = genericPoint B)
    (hξ : IsIso (h.fiberToSpecResidueField (genericPoint B))) :
    IsIso (h.stalkMap (genericPoint A)) := by
  have : IsIso (h.fiberToSpecResidueField (h (genericPoint A))) := by
    rw [hη]
    exact hξ
  have : IsIso (h.residueFieldMap (genericPoint A)) :=
    AlgebraicGeometry.isIso_residueFieldMap_of_isIso_fiberToSpecResidueField h (genericPoint A)
  have : IsIso (B.residue (h (genericPoint A))) := by
    rw [hη]
    exact AlgebraicGeometry.isIso_residue_genericPoint B
  have := AlgebraicGeometry.isIso_residue_genericPoint A
  have hnat : IsIso (B.residue (h (genericPoint A)) ≫ h.residueFieldMap (genericPoint A)) :=
    inferInstance
  rw [Scheme.residue_residueFieldMap] at hnat
  exact IsIso.of_isIso_comp_right _ (A.residue (genericPoint A))

/-- **The second factor of the Stein factorization is an isomorphism over a normal scheme** (see
also [Stacks, Tag 0AY8]).  Let `f : X ⟶ S` be a proper morphism from a reduced scheme to a normal
integral scheme with generic point `ξ`.  If the generic points of the irreducible components of
`X` map to `ξ` and `H⁰(X_ξ, 𝒪) = κ(ξ)`, then the second factor of the Stein factorization of `f`
is an isomorphism. -/
theorem isIso_fromNormalization_of_isNormal (f : X ⟶ S) [IsProper f] [IsIntegral S]
    [AlgebraicGeometry.IsNormal S] [IsReduced X]
    (hgen : ∀ x : X, x ∈ genericPoints X → f x = genericPoint S)
    (hΓ : IsIso (f.fiberToSpecResidueField (genericPoint S)).appTop) :
    IsIso f.fromNormalization := by
  have hfib := isIso_fiberToSpecResidueField_fromNormalization_genericPoint f hΓ
  have := nonempty_of_isIso_fiberToSpecResidueField f.fromNormalization _ hfib
  have hmaps : ∀ z ∈ genericPoints f.normalization, f.fromNormalization z = genericPoint S :=
    fun _ hz ↦ fromNormalization_apply_of_mem_genericPoints f hgen hz
  have : IsIntegral f.normalization := isIntegral_of_subsingleton_genericPoints _
    ((subsingleton_preimage_of_isIso_fiberToSpecResidueField f.fromNormalization _ hfib).anti hmaps)
  have hη : f.fromNormalization (genericPoint f.normalization) = genericPoint S := by
    refine hmaps _ ?_
    rw [genericPoints_eq_singleton]
    exact Set.mem_singleton _
  have hbij : Set.BijOn f.fromNormalization (genericPoints f.normalization)
      (genericPoints S) := by
    rw [genericPoints_eq_singleton, genericPoints_eq_singleton, ← hη, ← Set.image_singleton]
    exact (Set.injOn_singleton _ _).bijOn_image
  refine AlgebraicGeometry.isIso_of_isIntegralHom_of_isBirational_of_isNormal f.fromNormalization
    (AlgebraicGeometry.isBirational_of_bijOn_of_isIso_stalkMap _ hbij fun z hz ↦ ?_)
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hz
  rw [hz]
  exact isIso_stalkMap_genericPoint f.fromNormalization hη hfib

/-- A proper morphism is geometrically connected if the first factor of its Stein factorization
is and the second is an isomorphism. -/
private theorem geometricallyConnected_of_isIso_fromNormalization (f : X ⟶ S) [IsProper f]
    [IsIso f.fromNormalization] (h : GeometricallyConnected f.toNormalization) :
    GeometricallyConnected f := by
  have : MorphismProperty.RespectsIso @GeometricallyConnected :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have h : GeometricallyConnected (f.toNormalization ≫ f.fromNormalization) :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected
      f.toNormalization f.fromNormalization).mpr h
  rwa [Scheme.Hom.toNormalization_fromNormalization] at h

/-- **Geometrically connected fibres over a normal scheme** ([Stacks, Tag 0AY8], the second
conclusion).  Let `f : X ⟶ S` be a proper morphism from a reduced scheme to a normal integral scheme
with generic point `ξ`.  If the generic points of the irreducible components of `X` map to `ξ` and
`H⁰(X_ξ, 𝒪) = κ(ξ)`, then `f` has geometrically connected fibres.  See also [EGA, III, 4.3.8]. -/
@[stacks 0AY8 "geometrically connected fibres"]
theorem geometricallyConnected_of_isNormal
    (f : X ⟶ S) [IsProper f] [IsIntegral S] [AlgebraicGeometry.IsNormal S] [IsReduced X]
    (hgen : ∀ x : X, x ∈ genericPoints X → f x = genericPoint S)
    (hΓ : IsIso ((Scheme.ΓSpecIso (S.residueField (genericPoint S))).inv ≫
      (f.fiberToSpecResidueField (genericPoint S)).appTop)) :
    GeometricallyConnected f := by
  have : IsIso f.fromNormalization :=
    isIso_fromNormalization_of_isNormal f hgen
      (IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (S.residueField (genericPoint S))).inv _)
  have := isProper_toNormalization f
  exact geometricallyConnected_of_isIso_fromNormalization f
    (geometricallyConnected_toNormalization_of_isProper f)

end DCAG.SteinFactorization
