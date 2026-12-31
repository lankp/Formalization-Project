/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedModulePullbacksExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.Sheaves.SectionsWithSupport.QuasiCompactOpenIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.SpecFieldModules

/-!
# The locus where the bottom cohomology of a derived pullback is locally free of a given rank

Let `X` be a scheme, `E` an object of `D(𝒪_X)`, `a` an integer and `r` a natural number. A morphism
`f : Y ⟶ X` is *universally of bottom rank `r`* if for every `g : Y' ⟶ Y` the `𝒪_{Y'}`-module
`H^a(L(g ∘ f)^* E)` is finite locally free of rank `r`. A locally closed immersion `j : Z ⟶ X` is a
*bottom rank `r` stratum* for `E` in degree `a` if `H^a(Lj^* E)` is finite locally free of rank `r`
and a morphism to `X` factors through `j` if and only if it is universally of bottom rank `r`
([Stacks, Tag 0BDL]).

Two bottom rank `r` strata are related by a unique isomorphism over `X`. A morphism universally of
bottom rank `r` has derived-fibre Betti number `β_a = r` at every point of its image.

For a finite type quasi-coherent `𝒪_X`-module `F` in degree `a` the rank `r` Fitting stratum of `F`
([Stacks, Tag 05P8]) is a bottom rank `r` stratum. The base-change formula
`H^a(L(g ∘ j)^* E) ≅ g^* H^a(Lj^* E)`, the finite presentation of the stratum, the criterion by
`H^a(Lf^* E)` alone and the closedness for `β_a ≤ r` are proved for such `E`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.BottomRankStratum

variable {X : Scheme.{u}}

/-! ### The bottom cohomology of a derived pullback -/

/-- Passing from a morphism of schemes to the underlying morphism of ringed spaces is compatible
with composition. -/
theorem comp_toLRSHom_toShHom {Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    (g ≫ f).toLRSHom.toShHom = g.toLRSHom.toShHom ≫ f.toLRSHom.toShHom := by
  simp only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom]

/-! ### Morphisms universally of bottom rank `r` -/

variable {E : DerivedCategory X.Modules} {a : ℤ} {r : ℕ}

/-! ### The derived-fibre Betti number along such a morphism -/

/-- Over a field a finite locally free sheaf of modules of rank `s` on the spectrum has global
sections of dimension `s`. Over a field the sheaf is the one associated to its module of global
sections, so finite local freeness of rank `s` is that of the module, which over a field is
dimension `s`. -/
theorem finrank_moduleSpecΓ_eq_of_isFiniteLocallyFreeOfRank {R : CommRingCat.{u}}
    (hR : IsField R) (M : (Spec R).Modules) (s : ℕ)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M s) :
    Module.finrank ↑R ↑(moduleSpecΓFunctor.obj M) = s := by
  let _ : Field ↑R := hR.toField
  have : IsIso (Scheme.Modules.fromTildeΓ (R := R) M) := SpecField.isIso_fromTildeΓ hR M
  let e : M ≅ AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M) :=
    (asIso (Scheme.Modules.fromTildeΓ (R := R) M)).symm
  exact Module.IsFiniteLocallyFreeOfRank.finrank_eq
    ((AlgebraicGeometry.isFiniteLocallyFreeOfRank_tilde_iff ↑R ↑(moduleSpecΓFunctor.obj M) s).mp
      (Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso e
        ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff M s).mpr h)))

end AlgebraicGeometry.BottomRankStratum
