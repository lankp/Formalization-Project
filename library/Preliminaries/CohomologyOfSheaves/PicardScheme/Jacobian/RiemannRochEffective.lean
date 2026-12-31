/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/RiemannRochEffective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Comma
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CommutativeAlgebra.Category.ModuleCat.Sheaf.FlatTensorShortExact
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.CommutativeAlgebra.Flat.BaseChange
public import Preliminaries.CommutativeAlgebra.Flat.BaseChangeAlongFlatAlgebra
public import Preliminaries.CommutativeAlgebra.Noetherian.TensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.MoreOnAlgebra.CharacterModule.Duality
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import Preliminaries.SheavesOfModules.SectionOfTop
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SheavesOnSpaces.PresheafOfModules.StalkMap
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.AlgebraicCurves.LinearSeries
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PicardSchemesOfCurves.Degree.Curve
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDegree

/-!
# Picard classes of degree at least the genus are effective

Let `X` be a proper scheme of dimension at most one over a field `k` whose global functions are the
constants. The degree of an invertible module `ℒ` is `χ(ℒ) - χ(𝒪_X)`, so `deg ℒ ≥ g` gives
`h⁰(ℒ) ≥ 1 + h¹(ℒ)`, and `ℒ` has a nonzero section. If `X` is integral, the zero scheme of the
section is an effective Cartier divisor.

## Main results

* `AlgebraicGeometry.exists_section_ne_zero_of_genus_le_invertibleCurveDegree`: the section.
* `AlgebraicGeometry.exists_isEffectiveCartierDivisor_picardClass_eq`: the effective divisor.

## References

* [Stacks Project, Tag 0BS6](https://stacks.math.columbia.edu/tag/0BS6)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The genus is the dimension of the first cohomology of the structure sheaf. -/
theorem genus_eq_finrank_cohomologyOverField_unit_one' :
    genus f = Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1) :=
  (structureSheafCohomologyIsoCohomologyOverField k f 1).toLinearEquiv.finrank_eq


/-- A module with nonzero cohomology in degree zero has a nonzero global section. -/
lemma exists_eval_top_ne_zero_of_nontrivial_h0 (L : X.Modules)
    (h : Nontrivial (cohomologyOverField k f L 0)) :
    ∃ s : L.sections, s.eval (Opposite.op ⊤) ≠ 0 := by
  have := h
  have : Nontrivial Γ(L, ⊤) :=
    (cohomologyOverFieldZeroEquivSections k f L).injective.nontrivial
  obtain ⟨t, ht⟩ := exists_ne (0 : Γ(L, ⊤))
  refine ⟨DCAG.PresheafOfModules.sectionOfTop L.val t, ?_⟩
  rw [show (DCAG.PresheafOfModules.sectionOfTop L.val t).eval (Opposite.op ⊤) = t from
    DCAG.PresheafOfModules.sectionOfTop_val_top L.val t]
  exact ht

variable [IsProper f] (hdim : topologicalKrullDim X ≤ 1)

include hdim in
/-- The cohomology of a proper scheme of dimension at most one over a field is zero in degrees above
one ([Stacks, Tag 02UZ]). -/
theorem isZero_cohomologyOverField_of_two_le' (F : X.Modules) (m : ℕ) (hm : 2 ≤ m) :
    IsZero (cohomologyOverField k f F m) :=
  isZero_cohomologyOverField_of_topologicalKrullDim_le k f F (d := 1) (by simpa using hdim)
    (by lia)

/-- An invertible module of degree at least the genus satisfies `h⁰(ℒ) ≥ 1 + h¹(ℒ)`. -/
theorem one_le_finrank_h0_of_genus_le_invertibleCurveDegree
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hdeg : (genus f : ℤ) ≤ @invertibleCurveDegree k _ X f _ hdim L hL) :
    1 + Module.finrank k (cohomologyOverField k f L 1) ≤
      Module.finrank k (cohomologyOverField k f L 0) := by
  have hdegeq := invertibleCurveDegree_eq_finrank_sub k f hdim L
  rw [hdegeq, finrank_cohomologyOverField_unit_zero_eq_one f,
    ← genus_eq_finrank_cohomologyOverField_unit_one' k f] at hdeg
  lia

/-- An invertible module of degree at least the genus has a nonzero global section. -/
theorem exists_section_ne_zero_of_genus_le_invertibleCurveDegree
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hdeg : (genus f : ℤ) ≤ @invertibleCurveDegree k _ X f _ hdim L hL) :
    ∃ s : L.sections, s.eval (op ⊤) ≠ 0 :=
  exists_eval_top_ne_zero_of_nontrivial_h0 k f L
    (Module.nontrivial_of_finrank_pos (R := k)
      (M := (cohomologyOverField k f L 0 : Type u)) (by
        have := one_le_finrank_h0_of_genus_le_invertibleCurveDegree
          k f hdim L hdeg
        lia))

/-- Let `X` be integral and proper of dimension at most one over a field `k`, with global functions
`k`. Every Picard class `c` of degree at least the genus is the class of an effective Cartier
divisor `D` that is finite locally free over `k` of degree `deg c`. -/
theorem exists_isEffectiveCartierDivisor_picardClass_eq [IsIntegral X]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (c : DCAG.Picard.ofScheme X)
    (hc : (genus f : ℤ) ≤ invertibleCurveDegreeHom k f hdim c) :
    ∃ (D : X.IdealSheafData) (_ : DCAG.Divisors.IsEffectiveCartierDivisor D) (d : ℕ),
      DCAG.Morphisms.IsFiniteLocallyFreeOfRank (D.subschemeι ≫ f) d ∧
      (d : ℤ) = invertibleCurveDegreeHom k f hdim c ∧ DCAG.Divisors.picardClass D = c := by
  set L := DCAG.Picard.picardRepresentative X.toRingedSpace c
  have hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L.obj := L.property
  obtain ⟨s, hs⟩ := exists_section_ne_zero_of_genus_le_invertibleCurveDegree k f hdim L.obj hc
  have hL' : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L.obj := hL
  set D := zeroScheme X L.obj (s.eval (op ⊤))
  have hcart : DCAG.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero L.obj (s.eval (op ⊤)) hs
  have hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L.obj s).1 hcart
  let : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
  have hrank := isFiniteLocallyFreeOfRank_divisorSubscheme k f hdim D
  have hclass : DCAG.Divisors.picardClass D = c := by
    refine Eq.trans ?_ (DCAG.Picard.classOf_picardRepresentative X.toRingedSpace c)
    exact ((DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
      ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection L.obj s hreg).symm⟩)
  refine ⟨D, hcart, _, hrank, ?_, hclass⟩
  rw [← hclass]
  exact (invertibleCurveDegreeHom_picardClass_of_isFiniteLocallyFreeOfRank k f hdim D _).symm

end AlgebraicGeometry

end
