/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/GeometricFieldChange/NoetherNormalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; proofs; names of modules.
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.RingTheory.DualNumber
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
import Mathlib.LinearAlgebra.Lagrange
import Preliminaries.Categories.Pullback
import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
import Preliminaries.SetTheory.Affine
import SchemeTheory.Descent.FpqcQuasiFinite
import SchemeTheory.Descent.Germ.OfSchemeHom
import SchemeTheory.Descent.Germ.TranscendenceDegree
import SchemeTheory.Descent.Germs.FiberDimension
import SchemeTheory.Descent.SchemeProperty.FpqcLocal
import SchemeTheory.Descent.SurjectiveEtaleDescent
import SchemeTheory.MoreOnMorphisms.FibreStalk
import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.StandardSmooth
import SchemeTheory.Schemes.Points.FieldValued
import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Quasi-finite morphisms to affine space

Let the fiber of a morphism `f : X ⟶ S` locally of finite type have dimension `d` at the point `x`.
In a neighborhood of `x` the morphism `f` factors through a quasi-finite morphism to the affine
space of dimension `d` over `S`.

## Main results

* `AlgebraicGeometry.exists_affineOpen_quasiFinite_affineSpace_factorization`: the factorization.

## References

* [EGA, IV 13.3.1.1]
* [Stacks, Tag 0CBH]
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let the fiber of a finite type algebra `A` over `R` have dimension `d` at `q`. There is `g` not
in `q` such that a localization of `A` at `g` is quasi-finite over a polynomial ring in `d`
variables over `R`. -/
private theorem exists_mvPolynomial_quasiFinite {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] (q : PrimeSpectrum A) (d : ℕ)
    (hd : Algebra.relativeDimensionAt R q.asIdeal = (d : WithBot ℕ∞)) :
    ∃ g ∉ q.asIdeal, ∀ (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away g B],
      ∃ φ : MvPolynomial (ULift.{u} (Fin d)) R →+* B,
        φ.comp MvPolynomial.C = (algebraMap A B).comp (algebraMap R A) ∧
          φ.FiniteType ∧ φ.QuasiFinite := by
  obtain ⟨g, hg, φ₀, hqf⟩ := Algebra.exists_quasiFinite_mvPolynomial_away q.asIdeal hd
  let φ : MvPolynomial (Fin d) R →+* Localization.Away g := φ₀.toRingHom
  have hφ : φ.comp MvPolynomial.C = algebraMap R (Localization.Away g) := φ₀.comp_algebraMap
  have hft : φ.FiniteType := .of_comp_finiteType (f := MvPolynomial.C) <| by
    rw [hφ, RingHom.finiteType_algebraMap]
    exact .trans (S := A) ‹_› inferInstance
  refine ⟨g, hg, fun B _ _ _ ↦ ?_⟩
  let e := IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) B
  let r := MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d)
  refine ⟨(e : Localization.Away g →+* B).comp (φ.comp r), RingHom.ext fun c ↦ ?_,
    (RingHom.FiniteType.of_surjective _ e.surjective).comp
      (hft.comp (.of_surjective _ r.surjective)),
    (RingHom.QuasiFinite.of_finite e.toRingEquiv.finite).comp
      (hqf.comp (.of_finite r.toRingEquiv.finite))⟩
  exact (congrArg e ((congrArg φ (r.commutes c)).trans (RingHom.congr_fun hφ c))).trans
    ((congrArg e (IsScalarTower.algebraMap_apply R A _ c)).trans (e.commutes _))

/-- Let `f : X ⟶ S` map the affine open subset `U` to the affine open subset `V`. A quasi-finite
ring homomorphism of finite type from a polynomial ring over `Γ(S, V)` to `Γ(X, U)` gives a
quasi-finite morphism over `S` from `U` to an affine space over `V`. -/
private theorem exists_hom_affineSpace {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} {V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V) {n : Type u}
    (φ : MvPolynomial n Γ(S, V) →+* Γ(X, U)) (hφ : φ.comp MvPolynomial.C = (f.appLE V U hUV).hom)
    (hft : φ.FiniteType) (hqf : φ.QuasiFinite) :
    ∃ π : U.toScheme ⟶ AffineSpace n V.toScheme,
      π ≫ (AffineSpace.over n V.toScheme).hom ≫ V.ι = U.ι ≫ f ∧
        (LocallyOfFiniteType π ∧ QuasiCompact π) ∧ LocallyQuasiFinite π := by
  let m := Spec.map (CommRingCat.ofHom φ)
  have : LocallyOfFiniteType m :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hft
  have : LocallyQuasiFinite m :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr hqf
  let j := (AffineSpace.SpecIso n Γ(S, V)).inv ≫ AffineSpace.map n hV.isoSpec.inv
  have : IsIso (AffineSpace.map n hV.isoSpec.inv) :=
    ⟨AffineSpace.map n hV.isoSpec.hom, by simp [← AffineSpace.map_comp],
      by simp [← AffineSpace.map_comp]⟩
  have : IsIso j := inferInstance
  refine ⟨hU.isoSpec.hom ≫ m ≫ j, ?_, ⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hj : j ≫ (AffineSpace.over n V.toScheme).hom ≫ V.ι =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hV.fromSpec := by
    change ((AffineSpace.SpecIso n Γ(S, V)).inv ≫ AffineSpace.map n hV.isoSpec.inv) ≫
      (AffineSpace n V.toScheme ↘ V.toScheme) ≫ V.ι = _
    simp only [Category.assoc, AffineSpace.map_over_assoc, AffineSpace.SpecIso_inv_over_assoc,
      hV.isoSpec_inv_ι]
  have hm : m ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = Spec.map (f.appLE V U hUV) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ, CommRingCat.ofHom_hom]
  simp only [Category.assoc, hj]
  rw [reassoc_of% hm, IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV,
    ← hU.isoSpec_hom_fromSpec, Category.assoc]

/-- **[Stacks, Tag 0CBH]** Let the fiber of a morphism `f : X ⟶ S` locally of finite type have
dimension `d` at the point `x`, and let `V` be an affine open neighborhood of `f x`. An affine open
neighborhood `U` of `x` has a quasi-finite morphism over `S` to the affine space of dimension `d`
over `V`. -/
@[stacks 0CBH, ega "IV 13.3.1.1" "quasi-finite factoriz."]
theorem exists_affineOpen_quasiFinite_affineSpace_factorization
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (x : X) (V : S.affineOpens) (hxV : f x ∈ V.1) (d : ℕ)
    (hd : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (d : WithBot ℕ∞)) :
    ∃ (U : X.affineOpens) (_hxU : x ∈ U.1)
      (_hUV : U.1 ≤ f ⁻¹ᵁ V.1)
      (π : U.1.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) V.1.toScheme),
      (π ≫ (AffineSpace.over (ULift.{u} (Fin d)) V.1.toScheme).hom ≫ V.1.ι =
        U.1.ι ≫ f) ∧
      ((LocallyOfFiniteType π ∧ QuasiCompact π) ∧ LocallyQuasiFinite π) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (f ⁻¹ᵁ V.1).isOpen
  let : Algebra Γ(S, V.1) Γ(X, W) := (f.appLE V.1 W hWV).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, V.1) Γ(X, W) := f.finiteType_appLE V.2 hW hWV
  obtain ⟨g, hg, h⟩ := exists_mvPolynomial_quasiFinite (hW.primeIdealOf ⟨x, hxW⟩) d
    ((fiberDimensionAt_eq_relativeDimensionAt_chart f V ⟨W, hW⟩ hWV x hxW).symm.trans hd)
  have hgW : X.basicOpen g ≤ W := X.basicOpen_le g
  have := hW.isLocalization_basicOpen g
  obtain ⟨φ, hφ, hft, hqf⟩ := h Γ(X, X.basicOpen g)
  have hx : x ∈ X.basicOpen g := by
    have hx' : hW.primeIdealOf ⟨x, hxW⟩ ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen g :=
      (hW.fromSpec_preimage_basicOpen g).ge hg
    have hx'' : hW.fromSpec (hW.primeIdealOf ⟨x, hxW⟩) ∈ X.basicOpen g := hx'
    rwa [hW.fromSpec_primeIdealOf ⟨x, hxW⟩] at hx''
  exact ⟨⟨_, hW.basicOpen g⟩, hx, hgW.trans hWV, exists_hom_affineSpace f (hW.basicOpen g) V.2
    (hgW.trans hWV) φ (hφ.trans (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.appLE_map f hWV (homOfLE hgW).op))) hft hqf⟩

end AlgebraicGeometry
