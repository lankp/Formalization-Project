/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/LargeFieldPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.TotallySplit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.CommutativeAlgebra.Jacobson.Nullstellensatz
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Field-valued points over a large field

## Main definitions

* `AlgebraicGeometry.Space.siteFieldPointOfSchemeMap`: a morphism of schemes `Spec K ⟶ U`, as a
  field-valued point of the presheaf that `U` represents.
* `AlgebraicGeometry.Space.canonicalSiteFieldPoint`: the field-valued point `Spec κ(x) ⟶ U`.

## Main results

* `Algebra.nonempty_algHom_of_card_lt`: an extension of a field `k` embeds into each algebraically
  closed extension of larger cardinality.
* `AlgebraicGeometry.exists_spec_lift_of_large_field`: a morphism `Spec K ⟶ Y`, with `K` large and
  algebraically closed, lifts along `X ⟶ Y` through each point of `X` over its image.
* `AlgebraicGeometry.Space.canonicalSiteFieldPoint_class_eq`: a field-valued point with image `x`
  and `Spec κ(x) ⟶ U` represent the same point of the presheaf.

## References

* [Stacks Project, Tag 01J9](https://stacks.math.columbia.edu/tag/01J9)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 046V](https://stacks.math.columbia.edu/tag/046V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

/-! ### Embeddings into a large algebraically closed field -/

/-- An extension `L` of a field `k` embeds over `k` into each algebraically closed extension `K`
with `#L < #K`. -/
theorem Algebra.nonempty_algHom_of_card_lt {k L K : Type u} [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] [IsAlgClosed K]
    (hcard : Cardinal.mk L < Cardinal.mk K) :
    Nonempty (L →ₐ[k] K) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[k] L)
  let : Field ((K ⊗[k] L) ⧸ m) := Ideal.Quotient.field m
  let : Algebra K ((K ⊗[k] L) ⧸ m) := Ideal.Quotient.algebra K
  have halg : Algebra.IsAlgebraic K ((K ⊗[k] L) ⧸ m) :=
    Algebra.isAlgebraic_tensorProduct_quotient_of_card_lt k L K (by simpa using hcard) m
  have : Algebra.IsIntegral K ((K ⊗[k] L) ⧸ m) := Algebra.isAlgebraic_iff_isIntegral.mp halg
  have hbij : Function.Bijective (algebraMap K ((K ⊗[k] L) ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := (K ⊗[k] L) ⧸ m)
  let e : K ≃ₐ[K] ((K ⊗[k] L) ⧸ m) :=
    AlgEquiv.ofBijective (Algebra.ofId K ((K ⊗[k] L) ⧸ m)) hbij
  exact ⟨(e.symm.toAlgHom.restrictScalars k).comp
    (((Ideal.Quotient.mkₐ K m).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight : L →ₐ[k] K ⊗[k] L))⟩

namespace AlgebraicGeometry

/-! ### Lifts of a point over a large field -/

/-- Let `f : X ⟶ Y` be a morphism of schemes, `g : Spec K ⟶ Y` with `K` algebraically closed, and
`x` a point of `X` over the image of `g`. If `#κ(x) < #K`, then `g` lifts to a morphism `Spec K ⟶ X`
with image `x`. -/
theorem exists_spec_lift_of_large_field
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (K : Type u) [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Y)
    (hpoint : f x = g (IsLocalRing.closedPoint K))
    (hcard : Cardinal.mk (X.residueField x) < Cardinal.mk K) :
    ∃ l : Spec (.of K) ⟶ X,
      l (IsLocalRing.closedPoint K) = x ∧ l ≫ f = g := by
  obtain ⟨⟨y, ψ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K Y).symm.surjective g
  have hsymm : (Scheme.SpecToEquivOfField K Y).symm ⟨y, ψ⟩ =
      Spec.map ψ ≫ Y.fromSpecResidueField y := rfl
  obtain rfl : f x = y :=
    hpoint.trans ((Scheme.Hom.comp_apply (Spec.map ψ) (Y.fromSpecResidueField y) _).trans
      (Scheme.fromSpecResidueField_apply _ _))
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Y.residueField (f x)) K := ψ.hom.toAlgebra
  obtain ⟨φ⟩ := Algebra.nonempty_algHom_of_card_lt
    (k := Y.residueField (f x)) (L := X.residueField x) (K := K) hcard
  have hφ : f.residueFieldMap x ≫ CommRingCat.ofHom φ.toRingHom = ψ := by
    ext a
    exact φ.commutes a
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecResidueField x, ?_, ?_⟩
  · exact (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)
  · rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Spec.map_comp_assoc]
    exact (congrArg (fun k ↦ Spec.map k ≫ Y.fromSpecResidueField (f x)) hφ).trans hsymm.symm

namespace Space

/-! ### Field-valued points of a representable presheaf -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of schemes `ρ : Spec K ⟶ U`, as a morphism of the big fppf site. -/
noncomputable def siteMapOfSchemeMap (U : BigFppfOver B S hS) {K : Type u} [Field K]
    (hK : B.Contains (Spec (.of K)))
    (ρ : Spec (.of K) ⟶ (BigFppfOver.toScheme B S hS).obj U) :
    B.obj hK ⟶ U.left :=
  B.inclusion.preimage ρ

/-- The morphism of schemes underlying `siteMapOfSchemeMap` is `ρ`. -/
theorem map_siteMapOfSchemeMap (U : BigFppfOver B S hS) {K : Type u} [Field K]
    (hK : B.Contains (Spec (.of K)))
    (ρ : Spec (.of K) ⟶ (BigFppfOver.toScheme B S hS).obj U) :
    B.inclusion.map (siteMapOfSchemeMap B S hS U hK ρ) = ρ :=
  B.inclusion.map_preimage _

/-- A morphism of schemes `ρ : Spec K ⟶ U`, as a field-valued point of the presheaf that `U`
represents. -/
noncomputable def siteFieldPointOfSchemeMap (U : BigFppfOver B S hS) {K : Type u} [Field K]
    (hK : B.Contains (Spec (.of K)))
    (ρ : Spec (.of K) ⟶ (BigFppfOver.toScheme B S hS).obj U) :
    FieldValuedPoint B S hS (yoneda.obj U) :=
  ⟨K, hK, B.inclusion.map (siteMapOfSchemeMap B S hS U hK ρ ≫ U.hom),
    Over.homMk (siteMapOfSchemeMap B S hS U hK ρ)⟩

/-- The morphism of schemes underlying `siteFieldPointOfSchemeMap` is `ρ`. -/
theorem map_siteFieldPointOfSchemeMap_value_left (U : BigFppfOver B S hS) {K : Type u} [Field K]
    (hK : B.Contains (Spec (.of K)))
    (ρ : Spec (.of K) ⟶ (BigFppfOver.toScheme B S hS).obj U) :
    B.inclusion.map (siteFieldPointOfSchemeMap B S hS U hK ρ).value.left = ρ :=
  map_siteMapOfSchemeMap B S hS U hK ρ

/-- The field-valued point `Spec κ(x) ⟶ U` of the presheaf that `U` represents. -/
noncomputable def canonicalSiteFieldPoint (U : BigFppfOver B S hS)
    (x : (BigFppfOver.toScheme B S hS).obj U) :
    FieldValuedPoint B S hS (yoneda.obj U) :=
  siteFieldPointOfSchemeMap B S hS U (B.residueField_spec_contains U.left.property x)
    (((BigFppfOver.toScheme B S hS).obj U).fromSpecResidueField x)

/-- The field-valued point `Spec κ(x) ⟶ U` lies over `x`. -/
theorem canonicalSiteFieldPoint_point (U : BigFppfOver B S hS)
    (x : (BigFppfOver.toScheme B S hS).obj U) :
    (toSchemeFieldValuedPoint B S hS U (canonicalSiteFieldPoint B S hS U x)).point = x := by
  have h : (toSchemeFieldValuedPoint B S hS U (canonicalSiteFieldPoint B S hS U x)).map =
      ((BigFppfOver.toScheme B S hS).obj U).fromSpecResidueField x :=
    map_siteFieldPointOfSchemeMap_value_left B S hS U _ _
  change (toSchemeFieldValuedPoint B S hS U (canonicalSiteFieldPoint B S hS U x)).map _ = x
  rw [h]
  exact Scheme.fromSpecResidueField_apply x _

/-- A field-valued point `p` of the presheaf that `U` represents is dominated by `q` if the morphism
`p` of schemes factors through `q`. -/
theorem dominates_of_scheme_map (U : BigFppfOver B S hS)
    (p q : FieldValuedPoint B S hS (yoneda.obj U))
    (c : Spec (.of p.carrier) ⟶ Spec (.of q.carrier))
    (hc : c ≫ B.inclusion.map q.value.left = B.inclusion.map p.value.left) :
    FieldValuedPoint.Dominates B S hS (yoneda.obj U) p q := by
  have hq : B.inclusion.map q.value.left ≫ B.inclusion.map U.hom = q.toBase := by
    rw [← B.inclusion.map_comp]
    exact congrArg B.inclusion.map q.value.w
  have hp : B.inclusion.map p.value.left ≫ B.inclusion.map U.hom = p.toBase := by
    rw [← B.inclusion.map_comp]
    exact congrArg B.inclusion.map p.value.w
  have hbase : B.inclusion.preimage (X := B.obj p.contained) (Y := B.obj q.contained) c ≫
      (⟨q.toBase⟩ : B.obj q.contained ⟶ B.obj hS) =
      (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hS) := by
    apply B.inclusion.map_injective
    rw [B.inclusion.map_comp, B.inclusion.map_preimage]
    change c ≫ q.toBase = p.toBase
    rw [← hq, ← Category.assoc, hc, hp]
  refine ⟨Over.homMk (B.inclusion.preimage (X := B.obj p.contained)
    (Y := B.obj q.contained) c) hbase, ?_⟩
  change Over.homMk (B.inclusion.preimage (X := B.obj p.contained)
    (Y := B.obj q.contained) c) hbase ≫ q.value = p.value
  ext
  change B.inclusion.map (B.inclusion.preimage (X := B.obj p.contained)
    (Y := B.obj q.contained) c ≫ q.value.left) = B.inclusion.map p.value.left
  rw [B.inclusion.map_comp, B.inclusion.map_preimage]
  exact hc

/-- A field-valued point with image `x` and `Spec κ(x) ⟶ U` represent the same point of the presheaf
that `U` represents. -/
theorem canonicalSiteFieldPoint_class_eq (U : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj U))
    (x : (BigFppfOver.toScheme B S hS).obj U)
    (hx : (toSchemeFieldValuedPoint B S hS U p).point = x) :
    (canonicalSiteFieldPoint B S hS U x).class B S hS (yoneda.obj U) =
      p.class B S hS (yoneda.obj U) := by
  classical
  obtain ⟨e, he, -⟩ := _root_.AlgebraicGeometry.FieldValuedPoint.canonical_isSmallest x
    (toSchemeFieldValuedPoint B S hS U p) (hx.trans (Scheme.fromSpecResidueField_apply x _).symm)
  refine FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS (yoneda.obj U)
    (FieldValuedPoint.hasCommonExtension_symm B S hS (yoneda.obj U)
      ⟨p, FieldValuedPoint.dominates_refl B S hS (yoneda.obj U) p,
        dominates_of_scheme_map B S hS U p (canonicalSiteFieldPoint B S hS U x) e ?_⟩)
  have h : B.inclusion.map (canonicalSiteFieldPoint B S hS U x).value.left =
      ((BigFppfOver.toScheme B S hS).obj U).fromSpecResidueField x :=
    map_siteFieldPointOfSchemeMap_value_left B S hS U _ _
  rw [h]
  exact he

end Space

end AlgebraicGeometry

end
