/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.HigherDirectImageAffine.BasisVanishing
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives

/-!
# Higher direct images along an affine morphism

* `AffineHigherDirectImage.isZero_rightDerivedPlus_pushforward_of_isZero_hgroup_preimage`: for a
  morphism `f` and a module `F`, `Rⁿ f_* F = 0` if `Hⁿ(f⁻¹(V), F) = 0` for the `V` of a basis of the
  target.
* `DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom`: the
  higher direct images of a quasi-coherent module along an affine morphism vanish in positive
  degrees.

## References

* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.SheafifiedHigherDirectImage
open AlgebraicGeometry RingedSpaceModuleAdjunction
open scoped ZeroObject

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

/-! ### Higher direct images from the cohomology over a basis of the target -/

namespace DCAG.AffineHigherDirectImage

open DCAG.Cohomology.HigherDirectImagePresheaf

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] RingedSpaceModuleAdjunction.modulePushforward_isRightAdjoint

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The presheaf `V ↦ H ⁿ(f⁻¹(V), F)` of abelian groups on `S`. -/
abbrev preimageCohomologyPresheaf (F : X.Modules) (n : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{u} (DCAG.SchemeCohomology.ringedSpace S).carrier :=
  (PresheafOfModules.toPresheaf
      (structureSheafRing (DCAG.SchemeCohomology.ringedSpace S)).obj).obj
    (((cohFunctor.{u, u, u, u, u, u} (opensMap (DCAG.SchemeCohomology.hom f))
      (structureSheafRing (DCAG.SchemeCohomology.ringedSpace X))
      (structureSheafRing (DCAG.SchemeCohomology.ringedSpace S))
      (structureSheafHom (DCAG.SchemeCohomology.hom f))).rightDerived n).obj F)

/-- The presheaf `V ↦ H ⁿ(f⁻¹(V), F)` is zero over `V` if `H ⁿ(f⁻¹(V), F)` is. -/
private theorem isZero_preimageCohomologyPresheaf_obj_of_isZero_hgroup (F : X.Modules) (n : ℕ)
    (V : S.Opens) (h : IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) n F)) :
    IsZero ((preimageCohomologyPresheaf f F n).obj (op V)) :=
  h.of_iso ((preimageCohomologyPresheafEvaluationIso (DCAG.SchemeCohomology.hom f) V n).app F)

/-- If `H ⁿ(f⁻¹(V), F) = 0` for every member `V` of a basis of the opens of `S`, then `R ⁿ f_* F =
0`. -/
theorem isZero_rightDerivedPlus_pushforward_of_isZero_hgroup_preimage (F : X.Modules) (n : ℕ)
    {B : Set S.Opens} (hB : Opens.IsBasis B)
    (hvan : ∀ V ∈ B, IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) n F)) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus (n : ℤ)).obj F) := by
  set RS := structureSheafRing (DCAG.SchemeCohomology.ringedSpace S) with hRS
  set Q := ((cohFunctor.{u, u, u, u, u, u} (opensMap (DCAG.SchemeCohomology.hom f))
    (structureSheafRing (DCAG.SchemeCohomology.ringedSpace X)) RS
    (structureSheafHom (DCAG.SchemeCohomology.hom f))).rightDerived n).obj F with hQ
  -- The cohomology presheaf of [Stacks, Tag 01E4] vanishes on `B`.
  have hPresheaf : ∀ V ∈ B, IsZero ((preimageCohomologyPresheaf f F n).obj (op V)) :=
    fun V hV ↦ isZero_preimageCohomologyPresheaf_obj_of_isZero_hgroup f F n V (hvan V hV)
  have hModuleSheaf : IsZero ((PresheafOfModules.sheafification (𝟙 RS.obj)).obj Q) :=
    DCAG.Topology.BasisVanishing.isZero_sheafification_of_isZero_on_basis Q hB hPresheaf
  -- And the higher direct image is that sheafification.
  exact hModuleSheaf.of_iso
    ((higherDirectImageIsoSheafifyPreimageCohomology
      (DCAG.SchemeCohomology.hom f) n).app F)

end DCAG.AffineHigherDirectImage

namespace DCAG.Cohomology.Affine

open DCAG.Cohomology.Basis DCAG.Cohomology.BasisCycles DCAG.Cohomology.Cech
open DCAG.CategoryTheory.CechComplex DCAG.Cohomology.HigherDirectImagePresheaf
open DCAG.RingTheory.CechAcyclicity

/-! ### Serre vanishing on an affine open -/

section Serre

variable {X : Scheme.{u}}

export DCAG.Cohomology.Cech (isZero_hgroup_of_isAffineOpen)

end Serre

/-! ### Higher direct images along an affine morphism -/

section HigherDirectImage

/-- For an affine morphism `f` and a quasi-coherent module `F`, `Rⁿ f_* F` vanishes for every
natural number `n > 0`. -/
theorem isZero_rightDerivedPlus_pushforward_of_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [IsAffineHom f] [F.IsQuasicoherent] (n : ℕ) (hn : 0 < n) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus n).obj F) :=
  DCAG.AffineHigherDirectImage.isZero_rightDerivedPlus_pushforward_of_isZero_hgroup_preimage f F n
    S.isBasis_affineOpens fun V hV ↦ DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F
      (f ⁻¹ᵁ V) (hV.preimage f) n hn

/-- **Stacks 01XC.** For an affine morphism `f` and a quasi-coherent module `F`, `Rⁱ f_* F` vanishes
for every `i > 0`. -/
@[stacks 01XC]
theorem isZero_rightDerived_pushforward_of_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [IsAffineHom f] [F.IsQuasicoherent] (i : ℤ) (hi : 0 < i) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus i).obj F) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.toNat, Int.toNat_of_nonneg hi.le⟩
  exact isZero_rightDerivedPlus_pushforward_of_isAffineHom f F n (by exact_mod_cast hi)

end HigherDirectImage

end DCAG.Cohomology.Affine

end
