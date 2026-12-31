/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/PowerTorsionQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PowerTorsionMayerVietoris
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation

/-!
# Power torsion of morphisms in `D(𝒪_X)`: reduction to affine opens

Let `X` be a scheme, `f ∈ Γ(X, 𝒪_X)` and `E`, `F` objects of `D(𝒪_X)`. An open `W` has `f`-power
torsion morphisms if every morphism from a shift of `E|_W` to `F|_W` is annihilated by a power of
`f|_W`. The property passes from two opens and their intersection to the union. If it holds for all
affine opens of a quasi-separated scheme, it therefore holds for all quasi-compact opens.

## Main definitions

* `DCAG.DerivedQCoh.HomPowerTorsionOn`: every morphism from a shift of `E|_W` to `F|_W` is
  annihilated by a power of `f|_W`.

## Main results

* `DCAG.DerivedQCoh.homPowerTorsionOn_sup`: the Mayer--Vietoris step.
* `DCAG.DerivedQCoh.homPowerTorsionOn_of_isCompact_of_affine`: from the affine opens to every
  quasi-compact open of a quasi-separated scheme.
* `DCAG.DerivedQCoh.homPowerTorsion_of_compact_of_affine`: the same on a quasi-compact
  quasi-separated scheme, read on `X` itself.
* `DCAG.DerivedQCoh.derivedRestrictImageOpensIso` and
  `DCAG.DerivedQCoh.homPowerTorsion_restrict_imageOpens`: restriction to an open of an open
  subscheme is restriction to its image in the ambient scheme.

## References

* [Stacks, Tag 08EJ](https://stacks.math.columbia.edu/tag/08EJ)
* [Stacks, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks, Tag 08BU](https://stacks.math.columbia.edu/tag/08BU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.SiteModules
open DCAG.ExtensionByZero
open DCAG.Duality.OpenImmersion (derivedRestrict)
open scoped IsMulCommutative

universe u

namespace DCAG.DerivedQCoh

open DCAG.Koszul.PowerLift
open DCAG.DerivedCategoryComparisons (mapDerivedCategoryCompIso mapDerivedCategoryIsoOfNatIso)

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Scheme.Modules.restrictFunctor_preservesFiniteLimits
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-! ### Restriction to an open of an open subscheme -/

/-- Restriction of modules to an open of an open subscheme is restriction to its image in the
scheme. -/
public def restrictFunctorImageOpensIso {X : Scheme.{u}} (W : X.Opens)
    (U : W.toScheme.Opens) :
    Scheme.Modules.restrictFunctor (W.ι ''ᵁ U).ι ≅
      (Scheme.Modules.restrictFunctor W.ι ⋙ Scheme.Modules.restrictFunctor U.ι) ⋙
        Scheme.Modules.restrictFunctor (W.ι.isoImage U).inv :=
  Scheme.Modules.restrictFunctorCongr (W.ι.isoImage_inv_ι U).symm ≪≫
    Scheme.Modules.restrictFunctorComp (W.ι.isoImage U).inv (U.ι ≫ W.ι) ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorComp U.ι W.ι) _

/-- `DCAG.DerivedQCoh.restrictFunctorImageOpensIso` on the unbounded derived categories. -/
public def derivedRestrictImageOpensIso {X : Scheme.{u}} (W : X.Opens)
    (U : W.toScheme.Opens) :
    derivedRestrict (W.ι ''ᵁ U).ι ≅
      (derivedRestrict W.ι ⋙ derivedRestrict U.ι) ⋙
        derivedRestrict (W.ι.isoImage U).inv :=
  mapDerivedCategoryIsoOfNatIso _ _ (restrictFunctorImageOpensIso W U) ≪≫
    mapDerivedCategoryCompIso _ _ ≪≫
      Functor.isoWhiskerRight (mapDerivedCategoryCompIso _ _) _

/-- Pulling a section back to an open of an open subscheme is pulling it back to the image and
then along `AlgebraicGeometry.Scheme.Hom.isoImage`. -/
public theorem appTop_imageOpens {X : Scheme.{u}} (W : X.Opens) (U : W.toScheme.Opens)
    (f : Γ(X, ⊤)) :
    (W.ι.isoImage U).inv.appTop (U.ι.appTop (W.ι.appTop f)) = (W.ι ''ᵁ U).ι.appTop f :=
  congrArg (fun φ : Γ(X, ⊤) ⟶ Γ((W.ι ''ᵁ U).toScheme, ⊤) ↦ φ f)
    (congrArg (fun m : (W.ι ''ᵁ U).toScheme ⟶ X ↦ m.appTop) (W.ι.isoImage_inv_ι U))

/-- Power torsion over an open of an open subscheme follows from power torsion over its image in
the ambient scheme. -/
public theorem homPowerTorsion_restrict_imageOpens {X : Scheme.{u}} (f : Γ(X, ⊤))
    (W : X.Opens) (U : W.toScheme.Opens) (E F : DerivedCategory X.Modules) (n : ℤ)
    (h : HomPowerTorsion
      (globalScalar (W.ι ''ᵁ U).toScheme.ringCatSheaf ((W.ι ''ᵁ U).ι.appTop f))
      (((derivedRestrict (W.ι ''ᵁ U).ι).obj E)⟦n⟧) ((derivedRestrict (W.ι ''ᵁ U).ι).obj F)) :
    HomPowerTorsion (globalScalar U.toScheme.ringCatSheaf (U.ι.appTop (W.ι.appTop f)))
      (((derivedRestrict U.ι).obj ((derivedRestrict W.ι).obj E))⟦n⟧)
      ((derivedRestrict U.ι).obj ((derivedRestrict W.ι).obj F)) := by
  refine homPowerTorsion_of_derivedRestrict (W.ι.isoImage U)
    (U.ι.appTop (W.ι.appTop f)) _ _ n ?_
  rw [appTop_imageOpens]
  exact HomPowerTorsion.of_iso_target ((derivedRestrictImageOpensIso W U).app F)
    (HomPowerTorsion.of_iso
      ((shiftFunctor (DerivedCategory (W.ι ''ᵁ U).toScheme.Modules) n).mapIso
        ((derivedRestrictImageOpensIso W U).app E)) h)

/-! ### The property of an open, and the induction -/

/-- Every morphism from each shift of the restriction of `E` to `W` into the restriction of `F`
to `W` is annihilated by a power of the restriction of `f`. -/
public def HomPowerTorsionOn {X : Scheme.{u}} (f : Γ(X, ⊤)) (E F : DerivedCategory X.Modules)
    (W : X.Opens) : Prop :=
  ∀ n : ℤ, HomPowerTorsion (globalScalar W.toScheme.ringCatSheaf (W.ι.appTop f))
    (((derivedRestrict W.ι).obj E)⟦n⟧) ((derivedRestrict W.ι).obj F)

/-- If two opens and their intersection have `f`-power torsion morphism groups, then so does
their union. -/
public theorem homPowerTorsionOn_sup {X : Scheme.{u}} (f : Γ(X, ⊤))
    (E F : DerivedCategory X.Modules) (U V : X.Opens) (hU : HomPowerTorsionOn f E F U)
    (hV : HomPowerTorsionOn f E F V) (hUV : HomPowerTorsionOn f E F (U ⊓ V)) :
    HomPowerTorsionOn f E F (U ⊔ V) := by
  intro n
  have hcover : ((U ⊔ V).ι ⁻¹ᵁ U) ⊔ ((U ⊔ V).ι ⁻¹ᵁ V) = ⊤ := by
    rw [← Scheme.Hom.preimage_sup]
    exact Scheme.Opens.ι_preimage_self _
  have himU : (U ⊔ V).ι ''ᵁ ((U ⊔ V).ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (le_sup_left : U ≤ U ⊔ V)]
  have himV : (U ⊔ V).ι ''ᵁ ((U ⊔ V).ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (le_sup_right : V ≤ U ⊔ V)]
  have himW : (U ⊔ V).ι ''ᵁ (((U ⊔ V).ι ⁻¹ᵁ U) ⊓ ((U ⊔ V).ι ⁻¹ᵁ V)) = U ⊓ V := by
    rw [← Scheme.Hom.preimage_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (le_trans inf_le_left (le_sup_left : U ≤ U ⊔ V))]
  have hU2 : HomPowerTorsionOn f E F ((U ⊔ V).ι ''ᵁ ((U ⊔ V).ι ⁻¹ᵁ U)) := by rwa [himU]
  have hV2 : HomPowerTorsionOn f E F ((U ⊔ V).ι ''ᵁ ((U ⊔ V).ι ⁻¹ᵁ V)) := by rwa [himV]
  have hW2 : HomPowerTorsionOn f E F
      ((U ⊔ V).ι ''ᵁ (((U ⊔ V).ι ⁻¹ᵁ U) ⊓ ((U ⊔ V).ι ⁻¹ᵁ V))) := by rwa [himW]
  exact homPowerTorsion_of_restrictions_ι ((U ⊔ V).ι.appTop f)
    ((U ⊔ V).ι ⁻¹ᵁ U) ((U ⊔ V).ι ⁻¹ᵁ V) hcover
    ((derivedRestrict (U ⊔ V).ι).obj E) ((derivedRestrict (U ⊔ V).ι).obj F)
    (fun m ↦ homPowerTorsion_restrict_imageOpens f (U ⊔ V) _ E F m (hU2 m))
    (fun m ↦ homPowerTorsion_restrict_imageOpens f (U ⊔ V) _ E F m (hV2 m))
    (fun m ↦ homPowerTorsion_restrict_imageOpens f (U ⊔ V) _ E F m (hW2 m)) n

/-- On a quasi-separated scheme, if every affine open has `f`-power torsion morphism groups for
`E` and `F`, then so does every quasi-compact open. -/
public theorem homPowerTorsionOn_of_isCompact_of_affine {X : Scheme.{u}}
    [QuasiSeparatedSpace X] (f : Γ(X, ⊤)) (E F : DerivedCategory X.Modules)
    (haffine : ∀ V : X.Opens, IsAffineOpen V → HomPowerTorsionOn f E F V)
    (W : X.Opens) (hW : IsCompact (W : Set X)) : HomPowerTorsionOn f E F W :=
  DCAG.AlgebraicGeometry.InductionPrinciple.induction_isCompact_open
    (HomPowerTorsionOn f E F) haffine
    (fun U V _ _ hU hV hUV ↦ homPowerTorsionOn_sup f E F U V hU hV hUV) W hW

/-- On a quasi-compact quasi-separated scheme, if every affine open has `f`-power torsion
morphism groups for `E` and `F`, then every morphism `E⟦n⟧ ⟶ F` is annihilated by a power of
`f`. -/
public theorem homPowerTorsion_of_compact_of_affine {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (f : Γ(X, ⊤)) (E F : DerivedCategory X.Modules)
    (haffine : ∀ V : X.Opens, IsAffineOpen V → HomPowerTorsionOn f E F V) (n : ℤ) :
    HomPowerTorsion (globalScalar X.ringCatSheaf f) (E⟦n⟧) F :=
  homPowerTorsion_of_derivedRestrict X.topIso.symm f E F n
    (homPowerTorsionOn_of_isCompact_of_affine f E F haffine ⊤
      (by simpa using isCompact_univ (X := X)) n)

end DCAG.DerivedQCoh
