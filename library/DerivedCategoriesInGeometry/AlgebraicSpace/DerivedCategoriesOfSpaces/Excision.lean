/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CompactGeneration/Excision.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ExtensionByZeroConservative
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution

/-!
# Excision for an elementary distinguished square

Let `(U ⊆ W, j : V ⟶ W)` be an elementary distinguished square of algebraic spaces.  A sheaf of
`𝒪_V`-modules `M` that restricts to zero on `U ×_W V` is `(j_! M)|_V`.

## Main results

* `AlgebraicGeometry.Space.isIso_edsEtale_unit_of_isZero_restrict`
* `AlgebraicGeometry.Space.isIso_derivedUnit_edsEtale_of_isZero_restrict`: the same on the
  unbounded derived category.

## References

* [Stacks Project, Tag 08GG](https://stacks.math.columbia.edu/tag/08GG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Let `M` be an `𝒪_V`-module that restricts to zero on `U ×_W V`.  Then `j_! M` restricts to zero
on `U`. -/
theorem isZero_restrict_edsOpen_edsEtale_shriek (M : Modules.{u, u} B S hS
      (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2)
    (hM : IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).obj M)) :
    IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).obj
        ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq)).obj M)) := by
  have h := isIso_restrictExtensionByZeroMap B S hS (isPullback_edsInter B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq))
  exact (((etaleModuleLowerShriek B S hS (edsFst B S hS hsq)
    (isEtale_edsFst B S hS hsq)).map_isZero hM)).of_iso
      (asIso ((restrictExtensionByZeroMap B S hS (isPullback_edsInter B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
        (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq))
        (etaleModuleLowerShriekAdjunction B S hS (edsFst B S hS hsq)
          (isEtale_edsFst B S hS hsq))).app M)).symm

/-- Let `F` be an `𝒪_W`-module that restricts to zero on `U`.  Then the counit `j_!(F|_V) ⟶ F` is an
isomorphism. -/
theorem isIso_edsEtale_counit_of_isZero_restrict_edsOpen (F : Modules.{u, u} B S hS W.1 W.2)
    (hF : IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).obj F)) :
    IsIso ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).counit.app F) := by
  have hSE := (mayerVietoris_shortExact_and_mem_distTriang B S hS hsq).1 F
  have hU : IsZero ((etaleModuleLowerShriek B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).obj ((etaleModulePullback.{u, u} B S hS
        (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)).obj F)) :=
    Functor.map_isZero _ hF
  have hP : IsZero ((etaleModuleLowerShriek B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq)).obj ((etaleModulePullback.{u, u} B S hS
        (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)).obj F)) :=
    Functor.map_isZero _ (((etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq)
      (isEtale_edsFst B S hS hsq)).map_isZero hF).of_iso ((edsFactorIsoOpen B S hS hsq).app F).symm)
  set εU := (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)).counit.app F
  set εV := (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)).counit.app F
  have hg : IsIso (biprod.desc εU εV) := by
    have : Epi (biprod.desc εU εV) := hSE.epi_g
    have : Mono (biprod.desc εU εV) := hSE.exact.mono_g (hP.eq_of_src _ _)
    exact isIso_of_mono_of_epi _
  rw [← biprod.inr_desc εU εV]
  exact IsIso.comp_isIso' (isoZeroBiprod hU).isIso_hom hg

/-- Let `M` be an `𝒪_V`-module that restricts to zero on `U ×_W V`.  Then the unit `M ⟶ (j_! M)|_V`
is an isomorphism. -/
theorem isIso_edsEtale_unit_of_isZero_restrict (M : Modules.{u, u} B S hS
      (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2)
    (hM : IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).obj M)) :
    IsIso ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).unit.app M) := by
  let j := edsEtaleHom B S hS hsq
  let hj := isEtale_edsEtaleHom B S hS hsq
  let adj := etaleModuleLowerShriekAdjunction B S hS j hj
  let η := adj.unit.app M
  have hε := isIso_edsEtale_counit_of_isZero_restrict_edsOpen B S hS hsq _
    (isZero_restrict_edsOpen_edsEtale_shriek B S hS hsq M hM)
  have : IsIso ((etaleModuleLowerShriek B S hS j hj).map η ≫
      adj.counit.app ((etaleModuleLowerShriek B S hS j hj).obj M)) := by
    rw [adj.left_triangle_components M]; infer_instance
  have := IsIso.of_isIso_comp_right ((etaleModuleLowerShriek B S hS j hj).map η)
    (adj.counit.app ((etaleModuleLowerShriek B S hS j hj).obj M))
  exact Functor.isIso_of_isIso_map_of_reflects_isZero (etaleModuleLowerShriek B S hS j hj)
    (isZero_of_isZero_etaleModuleLowerShriek B S hS j hj) η this

section Derived

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- Let `E` be an object of `D(𝒪_V)` whose cohomology sheaves restrict to zero on `U ×_W V`.  Then
the unit `E ⟶ (j_! E)|_V` is an isomorphism. -/
theorem isIso_derivedUnit_edsEtale_of_isZero_restrict
    (E : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2))
    (hE : ∀ i : ℤ, IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).obj ((DerivedCategory.homologyFunctor _ i).obj E))) :
    IsIso ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.unit.app E) :=
  Dualizing.PowerTorsionBaseChange.mapDerivedAdjunction_unit_isIso _ E
    fun i ↦ isIso_edsEtale_unit_of_isZero_restrict B S hS hsq _ (hE i)

/-- The cohomology sheaves of an object of `D(𝒪_V)` restrict to zero on `U ×_W V` if and only if the
object does. -/
theorem forall_isZero_restrict_homology_iff
    (E : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2)) :
    (∀ i : ℤ, IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).obj ((DerivedCategory.homologyFunctor _ i).obj E))) ↔
      IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).mapDerivedCategory.obj E) := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  exact forall_congr' fun i ↦ Iso.isZero_iff
    (((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
      (isEtale_edsSnd B S hS hsq)).mapDerivedCategoryHomologyIso i).app E).symm

end Derived

end Square

end AlgebraicGeometry.Space
