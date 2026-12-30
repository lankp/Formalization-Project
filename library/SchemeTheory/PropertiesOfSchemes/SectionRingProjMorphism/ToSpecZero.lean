/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjMorphism/ToSpecZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.TensorPowerTrivialize.Power
public import SchemeTheory.PropertiesOfSchemes.SectionRingProjOverlap.Basic
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.SectionRingChartBijective.Ratio
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Mathlib.Algebra.DirectSum.Module
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import Preliminaries.SheavesOfModules.TensorExactness
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjBasicOpen
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjLocalizedRingMap
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.SheavesOnSpaces.Basis.ModuleFMap
public import Preliminaries.SheavesOnSpaces.Basis.ModuleRestriction
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The canonical morphism to `Proj Γ_*(X, L)` over `Spec Γ(X, 𝒪_X)`

Let `X` be a scheme, `L` an ample invertible `𝒪_X`-module, `S = Γ_*(X, L)` its graded section
ring and `r : X ⟶ Proj S` the canonical morphism `DCAG.SectionRingProjMorphism.projHomOfIsAmple`
of Stacks Tag 01PZ. This file identifies the degree-zero part `S₀` with `Γ(X, 𝒪_X)`, shows that
the triangle

`r ≫ Proj.toSpecZero = X.toSpecΓ ≫ Spec (S₀ ≅ Γ(X, 𝒪_X))`

commutes, and deduces that `r` is an isomorphism when `X ⟶ Spec Γ(X, 𝒪_X)` is universally closed.

## Main definitions

* `DCAG.SectionRingProjMorphism.ToSpecZero.unitTrivialization`: the trivialization of the
  monoidal unit of `X.Modules` over `⊤`, with the section attached to `𝟙 (𝟙_)` as its basis.
* `DCAG.SectionRingProjMorphism.ToSpecZero.unitSec`: that same morphism `𝟙 (𝟙_)` read as a
  homogeneous element of degree zero of `Γ_*(X, L)`.

## Main results

* `DCAG.SectionRingProjMorphism.ToSpecZero.nvOpen_unitSec`: the unit section vanishes
  nowhere, `X_1 = X`.

## References

* [Stacks Project, Tag 01PZ](https://stacks.math.columbia.edu/tag/01PZ)
* [Stacks Project, Tag 01Q1](https://stacks.math.columbia.edu/tag/01Q1)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01W6](https://stacks.math.columbia.edu/tag/01W6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.GradedSections (powSections sectionRing)
open DCAG.AmpleFiniteAvoidance (nvOpen nvLocus grading)
open DCAG.SectionProduct (globalSection)
open DCAG.TensorPowerTrivialize (trivEquiv resTop)
open DCAG.SectionExtension (powSec)

universe u

namespace DCAG.SectionRingProjMorphism.ToSpecZero

section Monoidal

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

/-! ### The monoidal unit is the structure sheaf, sectionwise -/

/-- The monoidal unit of `X.Modules` is isomorphic to the structure sheaf of `X`, as a sheaf of
modules over itself. -/
noncomputable def unitTensorIso (X : Scheme.{u}) :
    𝟙_ X.Modules ≅ SheafOfModules.unit X.ringCatSheaf :=
  AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)

/-- The isomorphism between the sections of the monoidal unit over an open and the functions on
that open, the image of `DCAG.SectionRingProjMorphism.ToSpecZero.unitTensorIso` under
evaluation at the open. -/
noncomputable def unitSectionsIso (X : Scheme.{u}) (W : X.Opens) :
    (𝟙_ X.Modules).val.obj (op W) ≅ (SheafOfModules.unit X.ringCatSheaf).val.obj (op W) :=
  (Scheme.Modules.toPresheafOfModules X ⋙
    PresheafOfModules.evaluation X.ringCatSheaf.obj (op W)).mapIso (unitTensorIso X)

/-- The trivialization of the monoidal unit of `X.Modules` over all of `X` whose map over an open
is `DCAG.SectionRingProjMorphism.ToSpecZero.unitSectionsIso`. -/
noncomputable def unitTrivialization (X : Scheme.{u}) :
    DCAG.SheafDescent.Trivialization X.presheaf (𝟙_ X.Modules).val ⊤ where
  θ W _ := (unitSectionsIso X W).toLinearEquiv
  θ_naturality _ h' m := congrFun (congrArg (fun f => DFunLike.coe (ModuleCat.Hom.hom f))
    ((unitTensorIso X).hom.val.naturality h'.op)) m

variable {X : Scheme.{u}} (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- The unit of the section ring, `1 ∈ Γ(X, L ^⊗ 0) = Γ(X, 𝒪_X)`, as a homogeneous element of
degree zero: the identity of the monoidal unit. -/
noncomputable def unitSec (L : X.Modules) : powSections L 0 := 𝟙 (𝟙_ X.Modules)

/-- The unit section vanishes nowhere: `X_1 = X`. -/
theorem nvOpen_unitSec : nvOpen L (unitSec L) = ⊤ := by
  refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => ?_)
  rw [DCAG.AmpleFiniteAvoidance.coe_nvOpen]
  change x ∈ DCAG.Ample.nonvanishingLocus (MonoidalCategory.tensorPow L 0) _
  rw [DCAG.Ample.mem_nonvanishingLocus_iff]
  exact DCAG.NonvanishingOpen.notMem_maximalSmul_germ_basis (unitTrivialization X) trivial

omit [DCAG.Ample.IsInvertibleModule X L] in
/-- Restricting a global section to `⊤` changes nothing. -/
theorem resTop_top {M : X.Modules} (u : Γ(M, ⊤)) : resTop M u ⊤ = u := by
  change M.presheaf.map _ u = u
  rw [Subsingleton.elim (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) (𝟙 _)]
  simp

omit [DCAG.Ample.IsInvertibleModule X L] in
/-- The unit section is idempotent for the product of the section ring. -/
theorem mul_unitSec : DCAG.GradedSections.mul (unitSec L) (unitSec L) = unitSec L := by
  change unitSec L ≫ DCAG.GradedSections.mulMap (unitSec L) 0 = unitSec L
  rw [DCAG.GradedSections.mulMap_zero]
  exact Category.comp_id _

omit [DCAG.Ample.IsInvertibleModule X L] in
/-- The unit section is a right unit for the product of the section ring. -/
theorem mul_unitSec_right {d : ℕ} (a : powSections L d) :
    DCAG.GradedSections.mul a (unitSec L) = a := by
  change unitSec L ≫ DCAG.GradedSections.mulMap a 0 = a
  rw [DCAG.GradedSections.mulMap_zero]
  exact Category.id_comp _

end Monoidal

end DCAG.SectionRingProjMorphism.ToSpecZero

end
