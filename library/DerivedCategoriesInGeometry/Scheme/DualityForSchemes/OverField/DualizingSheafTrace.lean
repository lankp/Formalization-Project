/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteLowestCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingSheafProper
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf

/-!
# Duality on dualizing sheaves for a finite morphism

Let `f : Z ⟶ Spec k` be proper over a field and `g : Z' ⟶ Z` finite, with `Z'` of the same Krull
dimension as `Z`.  Then `g_* ω_{Z'}` is the sheaf of homomorphisms from `g_* 𝒪_{Z'}` to `ω_Z`.

## Main definitions

* `DCAG.FieldKernels.dualizingComplexQc`: the complex `f^! 𝒪_{Spec k}` as an object of the
  derived category of complexes with quasi-coherent cohomology.

## Main results

* `DCAG.FieldKernels.nonempty_dualizingComplexQc_comp_iso`: `(f ∘ g)^! 𝒪_{Spec k}` is
  isomorphic to `g^! f^! 𝒪_{Spec k}`.
* `DCAG.FieldKernels.nonempty_pushforward_dualizingSheaf_iso_homSheaf`: the isomorphism of
  `g_* ω_{Z'}` with the sheaf of homomorphisms from `g_* 𝒪_{Z'}` to `ω_Z`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DCAG.Duality Limits DCAG.DerivedModel
open DCAG.Perfect (derivedEquivalence)
open DCAG.AlgebraicGeometry.AffineQcohPushforward (pushforwardModules)
open RingedSpaceModuleAdjunction (homSheaf)

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

/-- The inverses of the two equivalences from the derived category of `𝒪_Z`-modules to its locally
small model are isomorphic. -/
def schemeModulesComparisonInverseIso (Z : Scheme.{u}) :
    (schemeModulesComparison Z).inverse ≅
      (derivedEquivalence (HasDerivedCategory.standard _)
        (Scheme.Modules.hasDerivedCategory Z)).inverse :=
  Iso.isoInverseOfIsoFunctor (Scheme.Modules.schemeModulesComparisonFunctorIso Z)

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsProper f]
  {Z' : Scheme.{u}} (g : Z' ⟶ Z)

/-- The complex `f^! 𝒪_{Spec k}` as an object of the derived category of complexes of `𝒪_Z`-modules
with quasi-coherent cohomology. -/
def dualizingComplexQc : quasiCoherentDerivedCategory Z :=
  Z.quasiCoherentModelEquiv.inverse.obj
    ((UpperShriek.nagata.shriek f (isShriekable_of_field f)).obj
      (derivedStructureSheafPlus (Spec (.of k)))).obj

/-- The complex underlying `dualizingComplexQc f` is `f^! 𝒪_{Spec k}`. -/
def dualizingComplexQcIso : (dualizingComplexQc f).obj ≅ dualizingComplex f :=
  (schemeModulesComparisonInverseIso Z).symm.app _

/-- The cohomology of `f^! 𝒪_{Spec k}` vanishes in the degrees below `-dim Z`. -/
theorem isGE_dualizingComplexQc : (dualizingComplexQc f).obj.IsGE (-(natDim Z : ℤ)) := by
  refine (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ ?_
  rw [← Scheme.isZero_homology_quasiCoherentModelEquiv_iff]
  let P := (UpperShriek.nagata.shriek f (isShriekable_of_field f)).obj
    (derivedStructureSheafPlus (Spec (.of k)))
  let e := Z.quasiCoherentModelEquiv.counitIso.app P.obj ≪≫
    (UpperShriek.shriekOfIsoOfIsProper nagataCompactification f
      (isShriekable_of_field f)).app (derivedStructureSheafPlus (Spec (.of k)))
  exact (isZero_homology_of_lt_of_isProper f i hi).of_iso
    ((@DerivedCategory.homologyFunctor Z.Modules _ _
      (Scheme.Modules.hasDerivedCategory Z) i).mapIso ((ObjectProperty.ι _).mapIso e))

/-- The complex `(f ∘ g)^! 𝒪_{Spec k}` is isomorphic to `g^! f^! 𝒪_{Spec k}` for `g` proper
[Stacks, Tag 0ATX]. -/
theorem nonempty_dualizingComplexQc_comp_iso [IsProper g]
    [CompactSpace Z'] [QuasiSeparatedSpace Z'] [CompactSpace Z] [QuasiSeparatedSpace Z] :
    Nonempty (dualizingComplexQc (g ≫ f) ≅ g.twistedInverseImageQc.obj (dualizingComplexQc f)) := by
  have hf := isShriekable_of_field f
  have hgf := isShriekable_of_field (g ≫ f)
  have hg : IsShriekable g :=
    ⟨hf.source_noetherian, ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩⟩
  let P := (UpperShriek.nagata.shriek f hf).obj (derivedStructureSheafPlus (Spec (.of k)))
  let e₁ := (UpperShriek.nagata.factorIso (rfl : g ≫ f = g ≫ f) hg hf hgf).app
    (derivedStructureSheafPlus (Spec (.of k)))
  let e₂ := (UpperShriek.shriekOfIsoOfIsProper nagataCompactification g hg).app P
  exact ⟨Z'.quasiCoherentModelEquiv.inverse.mapIso ((ObjectProperty.ι _).mapIso e₁ ≪≫ e₂ ≪≫
    Functor.mapIso _ (Z.quasiCoherentModelEquiv.counitIso.app P.obj).symm)⟩

/-- Let `f : Z ⟶ Spec k` be proper over a field and `g : Z' ⟶ Z` a finite morphism from a scheme of
the same Krull dimension.  Then `g_* ω_{Z'}` is isomorphic to the sheaf of homomorphisms from
`g_* 𝒪_{Z'}` to `ω_Z`, as a `g_* 𝒪_{Z'}`-module [Stacks, Tags 0AU3, 0AX2]. -/
theorem nonempty_pushforward_dualizingSheaf_iso_homSheaf [IsFinite g]
    (hd : natDim Z' = natDim Z) :
    Nonempty ((pushforwardModules g.base Z'.ringCatSheaf).obj (dualizingSheaf (g ≫ f)) ≅
      (homSheaf g.toRingCatSheafHom).obj (dualizingSheaf f)) := by
  have : AlgebraicGeometry.IsNoetherian Z := (isShriekable_of_field f).source_noetherian
  have : AlgebraicGeometry.IsNoetherian Z' := (isShriekable_of_field (g ≫ f)).source_noetherian
  have := isGE_dualizingComplexQc f
  obtain ⟨δ⟩ := g.nonempty_pushforward_homology_iso_homSheaf g.twistedInverseImageQcAdj
    (dualizingComplexQc f) (-(natDim Z : ℤ))
  obtain ⟨e⟩ := nonempty_dualizingComplexQc_comp_iso f g
  let H (W : Scheme.{u}) := DerivedCategory.homologyFunctor W.Modules (-(natDim Z : ℤ))
  let e₁ : dualizingSheaf (g ≫ f) ≅ (H Z').obj (dualizingComplexQc (g ≫ f)).obj :=
    eqToIso (by rw [dualizingSheaf, hd]) ≪≫ (H Z').mapIso (dualizingComplexQcIso (g ≫ f)).symm
  let e₂ := e₁ ≪≫ (H Z').mapIso ((ObjectProperty.ι _).mapIso e)
  let e₃ : (H Z).obj (dualizingComplexQc f).obj ≅ dualizingSheaf f :=
    (H Z).mapIso (dualizingComplexQcIso f)
  exact ⟨(pushforwardModules g.base Z'.ringCatSheaf).mapIso e₂ ≪≫ δ ≪≫
    (homSheaf g.toRingCatSheafHom).mapIso e₃⟩

end DCAG.FieldKernels
