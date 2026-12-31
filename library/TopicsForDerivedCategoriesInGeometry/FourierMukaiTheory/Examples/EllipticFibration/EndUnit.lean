/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic

/-!
# Endomorphisms of the structure sheaf

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem is applied
to `E = 𝒪_C` for the fibre `C` over `k`, and needs `E ≠ 0` and every nonzero endomorphism of `E`
to be invertible (`End(𝒪_C) = H⁰(C, 𝒪_C) = k`, a field).  This file proves both for any algebraic
space `X` whose ring of global functions `Γ(X, 𝒪_X)` (AxiomMath's `GlobalSectionRing` of the
structure sheaf of the small étale site) is a field, in `D(𝒪_X)` (`isIso_of_ne_zero`,
`not_isZero_structureObj`).

## Main definitions

* `DCAG.Examples.Elliptic.endUnitSection`: the global section `f(1)` of an endomorphism
  `f` of the unit module, as an element of the ring of global sections.
* `DCAG.Examples.Elliptic.GlobalFunctionsIsField`: `Γ(X, 𝒪_X)` is a field: the ring of
  global sections of the structure sheaf of the small étale site of `X` (AxiomMath's
  `GlobalSectionRing`).

## Main results

* `DCAG.Examples.Elliptic.endUnitSection_injective`: an endomorphism of the unit module is
  determined by the section `f(1)`.
* `DCAG.Examples.Elliptic.not_isZero_unit`: the unit module is nonzero when its ring of
  global sections is a field.

* `DCAG.Examples.Elliptic.isIso_of_ne_zero`: every nonzero endomorphism of `𝒪_X` in `D(𝒪_X)`
  is invertible when `Γ(X, 𝒪_X)` is a field (the first hypothesis of the spherical-twist theorem for
  `E = 𝒪_X`).
* `DCAG.Examples.Elliptic.not_isZero_structureObj`: `𝒪_X` is nonzero in `D(𝒪_X)` when `Γ(X,
  𝒪_X)` is a field.

## References

* [GL26] Theorem 1.7.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

universe w v u

section Unit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})

/-- The global section `f(1)` of an endomorphism `f` of the unit module, as an element of the
ring of global sections. -/
def endUnitSection (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    DCAG.Cohomology.SiteModules.GlobalSectionRing R :=
  ⟨fun X ↦ (f.val.app X).hom (1 : R.obj.obj X),
    fun {_ _} φ ↦ ((SheafOfModules.unit R).unitHomEquiv f).property φ⟩

/-- The value of `endUnitSection f` over `X` is the value of `f` at `1`. -/
theorem endUnitSection_val (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) (X) :
    (endUnitSection R f).val X = (f.val.app X).hom (1 : R.obj.obj X) :=
  rfl

/-- An endomorphism of the ring `A` as a module over itself is multiplication by its value at
`1`. -/
theorem moduleCatEnd_apply {A : Type w} [Ring A] (φ : ModuleCat.of A A ⟶ ModuleCat.of A A)
    (a : A) : φ.hom a = a * φ.hom 1 := by
  have h := φ.hom.map_smul a (1 : A)
  rw [smul_eq_mul, mul_one] at h
  exact h

/-- **Composition of endomorphisms of the unit module is multiplication of global sections**:
`(f ≫ g)(1) = f(1) · g(1)`. -/
theorem endUnitSection_comp (f g : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    endUnitSection R (f ≫ g) = endUnitSection R f * endUnitSection R g :=
  Subtype.ext (funext fun X ↦ moduleCatEnd_apply (A := R.obj.obj X) (g.val.app X)
    ((f.val.app X).hom (1 : R.obj.obj X)))

/-- The global section attached to the identity of the unit module is `1`. -/
theorem endUnitSection_id : endUnitSection R (𝟙 _) = 1 :=
  Subtype.ext (funext fun _ ↦ rfl)

/-- An endomorphism `f` of the unit module is determined by the global section `f(1)`. -/
theorem endUnitSection_injective : Function.Injective (endUnitSection R) := fun _ _ h ↦
  (SheafOfModules.unit R).unitHomEquiv.injective
    (Subtype.ext (funext fun X ↦ congrFun (congrArg Subtype.val h) X))

/-- Every global section is `f(1)` for an endomorphism `f` of the unit module. -/
theorem endUnitSection_surjective : Function.Surjective (endUnitSection R) := fun a ↦
  ⟨(SheafOfModules.unit R).unitHomEquiv.symm ⟨fun j ↦ (a.1 j : R.obj.obj j), fun φ ↦ a.2 φ⟩,
    Subtype.ext (funext fun X ↦ congrFun (congrArg Subtype.val
      ((SheafOfModules.unit R).unitHomEquiv.apply_symm_apply
        ⟨fun j ↦ (a.1 j : R.obj.obj j), fun φ ↦ a.2 φ⟩)) X)⟩

/-- The global section attached to the zero endomorphism of the unit module is `0`. -/
theorem endUnitSection_zero : endUnitSection R 0 = 0 :=
  Subtype.ext (funext fun _ ↦ rfl)

/-- **A nonzero endomorphism of the unit module is invertible** when the ring of global sections
is a field. -/
theorem isIso_endUnit_of_ne_zero (hR : IsField (DCAG.Cohomology.SiteModules.GlobalSectionRing R))
    (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) (hf : f ≠ 0) : IsIso f := by
  have ha : endUnitSection R f ≠ 0 := fun h ↦
    hf (endUnitSection_injective R (h.trans (endUnitSection_zero R).symm))
  obtain ⟨b, hb⟩ := hR.mul_inv_cancel ha
  obtain ⟨g, rfl⟩ := endUnitSection_surjective R b
  refine ⟨g, endUnitSection_injective R ?_, endUnitSection_injective R ?_⟩
  · rw [endUnitSection_comp, hb, endUnitSection_id]
  · rw [endUnitSection_comp, hR.mul_comm, hb, endUnitSection_id]

/-- **The unit module is nonzero** when its ring of global sections is a field. -/
theorem not_isZero_unit (hR : IsField (DCAG.Cohomology.SiteModules.GlobalSectionRing R)) :
    ¬ IsZero (SheafOfModules.unit R) := fun h ↦ by
  have h1 : endUnitSection R (𝟙 _) = endUnitSection R 0 := congrArg _ (h.eq_of_src _ _)
  rw [endUnitSection_id, endUnitSection_zero] at h1
  exact hR.exists_pair_ne.elim fun x hx ↦ hx.elim fun y hxy ↦ hxy (by
    rw [← one_mul x, ← one_mul y, h1, zero_mul, zero_mul])

end Unit

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- `Γ(X, 𝒪_X)` is a field: the ring of global sections of the structure sheaf of the small étale
site of `X` (AxiomMath's `GlobalSectionRing`). -/
def GlobalFunctionsIsField : Prop :=
  IsField (DCAG.Cohomology.SiteModules.GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

/-- The property `GlobalFunctionsIsField X` holds if and only if the ring of global sections of the
structure sheaf on the small étale site of `X` is a field. -/
theorem globalFunctionsIsField_iff : GlobalFunctionsIsField X ↔
    IsField (DCAG.Cohomology.SiteModules.GlobalSectionRing
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :=
  Iff.rfl

variable {X}

/-- **Every nonzero endomorphism of `𝒪_X` in `D(𝒪_X)` is invertible** when `Γ(X, 𝒪_X)` is a field
(the first hypothesis of the spherical-twist theorem for `E = 𝒪_X`). -/
theorem isIso_of_ne_zero (hX : GlobalFunctionsIsField X)
    (t : IntegralTransform.structureObj X ⟶ IntegralTransform.structureObj X)
    (ht : t ≠ 0) : IsIso t := by
  obtain ⟨f, rfl⟩ :=
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).map_surjective t
  have hf : f ≠ 0 := fun h ↦ ht (by subst h; exact Functor.map_zero _ _ _)
  have := isIso_endUnit_of_ne_zero _ hX f hf
  exact Functor.map_isIso _ f

/-- **`𝒪_X` is nonzero in `D(𝒪_X)`** when `Γ(X, 𝒪_X)` is a field. -/
theorem not_isZero_structureObj (hX : GlobalFunctionsIsField X) :
    ¬ IsZero (IntegralTransform.structureObj X) := fun h ↦
  not_isZero_unit _ hX (IsZero.of_full_of_faithful_of_isZero
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0) _ h)

end DCAG.Examples.Elliptic
