/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PushforwardOfSupportedPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects

/-!
# Zero objects are perfect

## Main definitions

* `AlgebraicGeometry.Space.edsDerivedRestrictOpen`,
  `AlgebraicGeometry.Space.edsDerivedRestrictEtale`: the restrictions to the members of an
  elementary distinguished square, on derived categories.

## Main results

* `AlgebraicGeometry.RingedSite.isPerfectComplex_of_isZero`,
  `AlgebraicGeometry.RingedSite.isPerfect_of_isZero`: a zero complex and a zero object of `D(𝒪)` on
  a ringed site are perfect.
* `AlgebraicGeometry.RingedSite.IsPerfect.of_iso`: perfectness passes along an isomorphism.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08HK](https://stacks.math.columbia.edu/tag/08HK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v w m d

namespace AlgebraicGeometry.RingedSite

/-! ### Zero objects and isomorphisms, for perfectness on a ringed site -/

/-- A zero `𝒪`-module is a direct summand of a finite free `𝒪`-module. -/
private theorem isDirectSummandOfFiniteFreeOfIsZero {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {F : SheafOfModules.{m} R} (hF : IsZero F) : IsDirectSummandOfFiniteFree R F := by
  refine ⟨0, 0, 0, ?_⟩
  exact IsZero.eq_of_src (Functor.map_isZero _ hF) _ _

section Zero

variable (X : RingedSite.{u, v, w})
variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{m}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A zero complex of `𝒪`-modules on a ringed site is a perfect complex. -/
theorem isPerfectComplex_of_isZero
    {E : CochainComplex (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hE : IsZero E) :
    X.IsPerfectComplex E := by
  intro U
  refine ⟨(⊤ : Sieve U).arrows, ?_, ?_⟩
  · rw [Sieve.generate_sieve]
    exact X.J.top_mem U
  · intro Z f _
    have hz : IsZero (X.restrictComplex E Z) :=
      ((SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          Z).mapHomologicalComplex
        (ComplexShape.up ℤ)).map_isZero hE
    have hX (i : ℤ) : IsZero ((X.restrictComplex E Z).X i) :=
      (HomologicalComplex.eval _ (ComplexShape.up ℤ) i).map_isZero hz
    refine ⟨X.restrictComplex E Z, ⟨Set.finite_empty.subset ?_, fun i ↦ ?_⟩, 𝟙 _,
      inferInstance⟩
    · intro i hi
      exact absurd (hX i) hi
    · exact isDirectSummandOfFiniteFreeOfIsZero ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over
        Z) (hX i)

variable [HasSheafify X.J AddCommGrpCat.{m}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [HasDerivedCategory.{d} (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- A zero object of `D(𝒪)` is perfect. -/
theorem isPerfect_of_isZero
    {K : DerivedCategory (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (hK : IsZero K) : X.IsPerfect K :=
  ⟨0, X.isPerfectComplex_of_isZero (isZero_zero _),
    ⟨(DerivedCategory.Q.map_isZero (isZero_zero _)).iso hK⟩⟩

/-- Perfectness passes along an isomorphism of `D(𝒪)`. -/
theorem IsPerfect.of_iso
    {K K' : DerivedCategory (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (hK : X.IsPerfect K) (e : K ≅ K') : X.IsPerfect K' := by
  obtain ⟨E, hE, ⟨i⟩⟩ := hK
  exact ⟨E, hE, ⟨i ≪≫ e⟩⟩

end Zero

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The restriction `D(𝒪_X) ⥤ D(𝒪_U)` to the open subspace of an elementary distinguished square. -/
abbrev edsDerivedRestrictOpen :
    DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS (edsOpen B S hS hsq).1
        (edsOpen B S hS hsq).2) :=
  (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory

/-- The restriction `D(𝒪_X) ⥤ D(𝒪_V)` to the étale space of an elementary distinguished square. -/
abbrev edsDerivedRestrictEtale :
    DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
        (edsEtale B S hS hsq).2) :=
  (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory

end Square

end AlgebraicGeometry.Space
