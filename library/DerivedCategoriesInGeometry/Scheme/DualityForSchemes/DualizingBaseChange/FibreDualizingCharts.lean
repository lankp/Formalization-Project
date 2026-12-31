/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingBaseChange/FibreDualizingCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekStructureSheafCharts
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreOfOpenRestriction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension

/-!
# The fibres of `f^!𝒪_Y` are dualizing

Let `f : X ⟶ Y` be a flat morphism of `AlgebraicGeometry.FTS S`, `S` Noetherian, and `j` a
compactification. The derived pullback of `f^!𝒪_Y` to every fibre `X_y` is a dualizing complex
([Stacks, Tag 0BZZ]), from the affine chart description
`DCAG.Duality.upperShriekStructureSheafCharts` of `f^!𝒪_Y`.

On the chart `U' = Spec(A ⊗_R κ(y))` of `X_y` over affine opens `U = Spec A ⊆ X` and
`V = Spec R ⊆ Y`, the derived pullback of `f^!𝒪_Y` is the sheaf associated to
`ω^•_{A/R} ⊗ᴸ_A (A ⊗_R κ(y))`, by the affine comparison of [Stacks, Tag 08DW]; this is a
dualizing complex by [Stacks, Tag 0BZW] (2)(b), and [Stacks, Tag 0A86] glues.

## Main results

* `DCAG.Duality.hasDualizingModelOn_opensRange` — a dualizing model presented on a spectrum
  mapping isomorphically onto an open.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

universe u

/-- Extension of scalars along a ring isomorphism preserves finite limits. -/
private theorem preservesFiniteLimits_extendScalars_of_ringEquiv {A B : Type u} [CommRing A]
    [CommRing B] (e : A ≃+* B) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (e : A →+* B)) :=
  ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
    (RingHom.Flat.of_bijective e.bijective)

/-! ### A dualizing model on the image of an open immersion from a spectrum -/

namespace DCAG.Duality

/-- An open immersion `i : Spec B ⟶ Z` is, up to an isomorphism `B ≅ Γ(Z, i(Spec B))`, the inclusion
of its image. -/
private theorem exists_isIso_isoSpec_inv_comp_eq {Z : Scheme.{u}} {B : CommRingCat.{u}}
    (i : Spec B ⟶ Z) [IsOpenImmersion i] :
    ∃ ψ : B ⟶ Γ(Z, i.opensRange), IsIso ψ ∧
      (isAffineOpen_opensRange i).isoSpec.inv ≫ i.opensRange.ι = Spec.map ψ ≫ i := by
  have hW := isAffineOpen_opensRange i
  have hrange : Set.range i = Set.range hW.fromSpec := hW.range_fromSpec.symm
  let E := IsOpenImmersion.isoOfRangeEq i hW.fromSpec hrange
  have hψ : Spec.map (Spec.preimage E.inv) = E.inv := Spec.map_preimage _
  refine ⟨Spec.preimage E.inv, ?_, ?_⟩
  · have : IsIso (Scheme.Spec.map (Spec.preimage E.inv).op) := by
      change IsIso (Spec.map (Spec.preimage E.inv))
      rw [hψ]
      infer_instance
    have : IsIso (Spec.preimage E.inv).op := isIso_of_reflects_iso _ Scheme.Spec
    exact isIso_of_op _
  · rw [IsAffineOpen.isoSpec_inv_ι, hψ]
    exact (IsOpenImmersion.isoOfRangeEq_inv_fac i hW.fromSpec hrange).symm

/-- Restrictions along the two sides of a commutative square of open immersions agree. -/
private def restrictFunctorCompIsoOfEq {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c] [IsOpenImmersion d]
    (h : a ≫ b = c ≫ d) :
    Scheme.Modules.restrictFunctor b ⋙ Scheme.Modules.restrictFunctor a ≅
      Scheme.Modules.restrictFunctor d ⋙ Scheme.Modules.restrictFunctor c :=
  (Scheme.Modules.restrictFunctorComp a b).symm ≪≫ Scheme.Modules.restrictFunctorCongr h ≪≫
    Scheme.Modules.restrictFunctorComp c d

/-- **A dualizing model presented on a spectrum mapping isomorphically onto an open.** Let
`i : Spec B ⟶ Z` be an open immersion and `L ∈ D(𝒪_Z)`. If `L` restricted along `i` is the
sheaf associated to a dualizing complex `ω` over `B`, then `L` carries a dualizing model on the
affine open `i(Spec B)`: transport `ω` along the ring isomorphism `B ≅ Γ(Z, i(Spec B))`. -/
theorem hasDualizingModelOn_opensRange {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    {B : CommRingCat.{u}} (i : Spec B ⟶ Z) [IsOpenImmersion i] (L : DerivedCategory Z.Modules)
    (ω : @DerivedCategory (ModuleCat.{u} B) _ _ (HasDerivedCategory.standard _))
    [IsNoetherianRing B]
    (hω : @Dualizing.IsDualizingComplex B _ _ (HasDerivedCategory.standard _) ω)
    (e : (Scheme.Modules.restrictFunctor i).mapDerivedCategory.obj L ≅
      (@Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _ _
        (tilde.functor B) _ _ _).obj ω) :
    HasDualizingModelOn L i.opensRange (isAffineOpen_opensRange i) := by
  set W := i.opensRange
  have hW : IsAffineOpen W := isAffineOpen_opensRange i
  obtain ⟨ψ, _, hfac⟩ := exists_isIso_isoSpec_inv_comp_eq i
  have : IsNoetherianRing Γ(Z, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} B)
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(Z, W))
  let φ : B ≃+* Γ(Z, W) := (asIso ψ).commRingCatIsoToRingEquiv
  have := preservesFiniteLimits_extendScalars_of_ringEquiv φ
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ψ.hom) :=
    preservesFiniteLimits_extendScalars_of_ringEquiv φ
  let ω'' := (ModuleCat.extendScalars.{u, u, u} ψ.hom).mapDerivedCategory.obj ω
  have hω'' : Dualizing.IsDualizingComplex ω'' := Dualizing.isDualizingComplex_of_ringEquiv φ ω hω
  let i₁ := ((Dualizing.mapDerivedCategoryCompNatIso _ _ _ hW.restrictIsoSpecInvCompIso ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso).app
      ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj L)).symm
  let i₂ := (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (restrictFunctorCompIsoOfEq hfac) ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _)).symm).app L
  let i₄ := (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (DCAG.AffineTilde.tildeRestrictIso ψ) ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _)).symm).app ω
  let i₅ := (Dualizing.mapDerivedCategoryCompNatIso _ _ _
    (Iso.refl (tilde.functor Γ(Z, W) ⋙ Scheme.Modules.restrictFunctor hW.isoSpec.hom))).app ω''
  refine ⟨ω'', hω'', ⟨DCAG.Injectives.isoOfTargetModelIso W.toScheme.Modules
    (Scheme.Modules.restrictFunctor W.ι)
    (tilde.functor Γ(Z, W) ⋙ Scheme.Modules.restrictFunctor hW.isoSpec.hom) L ω'' ?_⟩⟩
  exact i₁ ≪≫ (Scheme.Modules.restrictFunctor hW.isoSpec.hom).mapDerivedCategory.mapIso
    (i₂ ≪≫ (Scheme.Modules.restrictFunctor (Spec.map ψ)).mapDerivedCategory.mapIso e ≪≫ i₄) ≪≫ i₅

end DCAG.Duality
