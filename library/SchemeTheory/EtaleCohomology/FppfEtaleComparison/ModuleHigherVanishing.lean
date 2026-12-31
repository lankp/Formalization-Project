/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/FppfEtaleComparison/ModuleHigherVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOnSites.HigherDirectImage.LocalVanishing
public import Preliminaries.CohomologyOnSites.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.ObjectSections.DerivedSectionsVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
import Mathlib.Algebra.Category.MonCat.Shrink
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily
import Mathlib.Topology.Category.TopCat.GrothendieckTopology
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.UniversallyClosed
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Abelian
import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
import Preliminaries.SetTheory.Cardinal.SizeBound
import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
import Preliminaries.SitesAndSheaves.CoverLifting
import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
import Preliminaries.Topology.Compact.LocallyQuasiCompact

/-!
# Vanishing of higher direct images of sheaves of modules

Let `f : (𝒞, 𝒪_𝒞) ⟶ (𝒟, 𝒪_𝒟)` be the morphism of ringed sites of a continuous functor `u : 𝒟 ⥤ 𝒞`.

## Main results

* `DCAG.Cohomology.ModuleDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve`: if every
  object of `𝒟` has a covering by objects `W` with `H^p(u(W), F) = 0`, then `R^p f_* F = 0`.
* `DCAG.Cohomology.ModuleDirectImageOnACover.isZero_rightDerived_evaluation_of_isZero_H'`: the
  cohomology of the sheaf of abelian groups of `F` decides whether that of `F` is zero.

## References

* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SheafifiedHigherDirectImage

namespace DCAG.Cohomology.ModuleDirectImageOnACover

universe v₁ u₁ v₂ u₂ uRing uMod w w'

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Reflect

variable {Dsite : Type u₁} [Category.{v₁} Dsite] {J𝒟 : GrothendieckTopology Dsite}
  (O𝒟 : Sheaf J𝒟 RingCat.{uRing})

/-- A sheaf of modules is zero if its sheaf of abelian groups is zero. -/
theorem isZero_of_isZero_toSheaf {X : SheafOfModules.{uMod} O𝒟}
    (h : IsZero ((SheafOfModules.toSheaf.{uMod} O𝒟).obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  refine (SheafOfModules.toSheaf.{uMod} O𝒟).map_injective ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp h

variable [HasSheafify J𝒟 AddCommGrpCat.{uMod}]
  [J𝒟.WEqualsLocallyBijective AddCommGrpCat.{uMod}]
  [J𝒟.HasSheafCompose (forget AddCommGrpCat.{uMod})]

/-- The sheafification of a presheaf of modules is zero if every section is locally zero. -/
theorem isZero_moduleSheafification_of_locallyZero
    (P : PresheafOfModules.{uMod} O𝒟.obj)
    (h : ∀ (V : Dsite) (x : ToType (P.presheaf.obj (op V))),
      Presheaf.equalizerSieve (F := P.presheaf) (X := op V) x 0 ∈ J𝒟 V) :
    IsZero ((moduleSheafification O𝒟).obj P) := by
  refine isZero_of_isZero_toSheaf O𝒟 (IsZero.of_iso ?_
    ((PresheafOfModules.sheafificationCompToSheaf (𝟙 O𝒟.obj)).app P))
  exact SheafifiedHigherDirectImage.isZero_presheafToSheaf_of_locallyZero J𝒟 P.presheaf h

end Reflect

section Criterion

variable {Dsite : Type u₁} [Category.{v₁} Dsite] {Csite : Type u₂} [Category.{v₂} Csite]
  {J𝒟 : GrothendieckTopology Dsite} {J𝒞 : GrothendieckTopology Csite}
  (u : Dsite ⥤ Csite) [u.IsContinuous J𝒟 J𝒞]
  (O𝒞 : Sheaf J𝒞 RingCat.{uRing}) (O𝒟 : Sheaf J𝒟 RingCat.{uRing})
  (φ : O𝒟 ⟶ (u.sheafPushforwardContinuous RingCat.{uRing} J𝒟 J𝒞).obj O𝒞)
  [HasSheafify J𝒞 AddCommGrpCat.{uMod}] [J𝒞.WEqualsLocallyBijective AddCommGrpCat.{uMod}]
  [HasSheafify J𝒟 AddCommGrpCat.{uMod}] [J𝒟.WEqualsLocallyBijective AddCommGrpCat.{uMod}]
  [J𝒟.HasSheafCompose (forget AddCommGrpCat.{uMod})]
  [EnoughInjectives (SheafOfModules.{uMod} O𝒞)]
  [(SheafOfModules.pushforward.{uMod} φ).Additive]
  [∀ V : Dsite, (_root_.SheafOfModules.evaluation O𝒞 (op (u.obj V))).Additive]

/-- Let `f : (𝒞, 𝒪_𝒞) ⟶ (𝒟, 𝒪_𝒟)` be the morphism of ringed sites of a continuous functor `u : 𝒟 ⥤
𝒞`. If every object of `𝒟` has a covering by objects `W` with `H^p(u(W), F) = 0`, then `R^p f_* F =
0`. -/
theorem isZero_rightDerived_pushforward_of_presieve (p : ℕ)
    (F : SheafOfModules.{uMod} O𝒞)
    (h : ∀ V : Dsite, ∃ R : Presieve V, Sieve.generate R ∈ J𝒟 V ∧
      ∀ ⦃W : Dsite⦄ (g : W ⟶ V), R g →
        IsZero (((_root_.SheafOfModules.evaluation O𝒞 (op (u.obj W))).rightDerived p).obj F)) :
    IsZero (((SheafOfModules.pushforward.{uMod} φ).rightDerived p).obj F) := by
  have : (cohFunctor u O𝒞 O𝒟 φ : SheafOfModules.{uMod} O𝒞 ⥤ _).Additive :=
    DCAG.Cohomology.SheafifiedHigherDirectImage.cohFunctor_additive u O𝒞 O𝒟 φ
  obtain ⟨e⟩ :=
    DCAG.Cohomology.SheafifiedHigherDirectImage.higherDirectImage_iso_sheafify_cohomologyPresheaf u
    O𝒞 O𝒟 φ p F
  refine IsZero.of_iso ?_ e
  refine isZero_moduleSheafification_of_locallyZero O𝒟 _ (fun V x ↦ ?_)
  obtain ⟨R, hgen, hvan⟩ := h V
  refine J𝒟.superset_covering ((Sieve.generate_le_iff R _).mpr (fun W g hg ↦ ?_)) hgen
  obtain ⟨ev⟩ := DCAG.Cohomology.SheafifiedHigherDirectImage.cohPresheafModule_evaluation_iso u O𝒞
    O𝒟 φ p F W
  have h0 : Subsingleton
      (((_root_.SheafOfModules.evaluation O𝒞 (op (u.obj W))).rightDerived p).obj F) :=
    ModuleCat.isZero_iff_subsingleton.mp (hvan g hg)
  have hz : IsZero ((PresheafOfModules.evaluation O𝒟.obj (op W)).obj
      (cohPresheafModule u O𝒞 O𝒟 φ p F)) :=
    IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr h0) ev
  have hsub : Subsingleton
      (ToType ((cohPresheafModule u O𝒞 O𝒟 φ p F).presheaf.obj (op W))) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  exact Subsingleton.elim _ _

end Criterion

/-- Whether `H^n(U, G) = 0` does not depend on the universe of the `Ext` groups. -/
theorem isZero_sheafCohomology_chgUniv {Csite : Type u₂} [Category.{uMod} Csite]
    (J𝒞 : GrothendieckTopology Csite) [HasSheafify J𝒞 AddCommGrpCat.{uMod}]
    [HasExt.{w} (Sheaf J𝒞 AddCommGrpCat.{uMod})]
    [HasExt.{w'} (Sheaf J𝒞 AddCommGrpCat.{uMod})]
    (G : Sheaf J𝒞 AddCommGrpCat.{uMod}) (n : ℕ) (U : Csite)
    (h : IsZero (Sheaf.H'.{w} G n U)) : IsZero (Sheaf.H'.{w'} G n U) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton] at h ⊢
  refine Equiv.subsingleton (β := ToType (Sheaf.H'.{w} G n U)) ?_
  exact Abelian.Ext.chgUniv.symm

section Bridge

variable {Csite : Type u₂} [Category.{uMod} Csite] (J𝒞 : GrothendieckTopology Csite)
  (O𝒞 : Sheaf J𝒞 RingCat.{uMod})
  [HasSheafify J𝒞 AddCommGrpCat.{uMod}] [J𝒞.WEqualsLocallyBijective AddCommGrpCat.{uMod}]
  [HasExt.{max u₂ uMod} (Sheaf J𝒞 AddCommGrpCat.{uMod})]
  [EnoughInjectives (Sheaf J𝒞 AddCommGrpCat.{uMod})]
  [EnoughInjectives (SheafOfModules.{uMod} O𝒞)]
  [HasExt.{max u₂ uMod} (SheafOfModules.{uMod} O𝒞)]

/-- Let `F` be a sheaf of modules. If `H^{p + 1}(W, F) = 0` for the sheaf of abelian groups of `F`,
then the `(p + 1)`-st right derived functor of sections over `W` on sheaves of modules is zero at
`F`. -/
theorem isZero_rightDerived_evaluation_of_isZero_H' (W : Csite) (p : ℕ)
    (F : SheafOfModules.{uMod} O𝒞)
    (h : IsZero (Sheaf.H'.{max u₂ uMod} ((SheafOfModules.toSheaf.{uMod} O𝒞).obj F) (p + 1) W)) :
    IsZero (((_root_.SheafOfModules.evaluation O𝒞 (op W)).rightDerived (p + 1)).obj F) :=
  ModuleCat.isZero_iff_subsingleton.mpr
    (ObjectSections.subsingleton_rightDerived_evaluation J𝒞 O𝒞 F W p h)

/-- `isZero_rightDerived_evaluation_of_isZero_H'` for `Ext` groups in any universe. -/
theorem isZero_rightDerived_evaluation_of_isZero_H'_chgUniv
    [HasExt.{w} (Sheaf J𝒞 AddCommGrpCat.{uMod})] (W : Csite) (p : ℕ)
    (F : SheafOfModules.{uMod} O𝒞)
    (h : IsZero (Sheaf.H'.{w} ((SheafOfModules.toSheaf.{uMod} O𝒞).obj F) (p + 1) W)) :
    IsZero (((_root_.SheafOfModules.evaluation O𝒞 (op W)).rightDerived (p + 1)).obj F) :=
  have h' : IsZero (Sheaf.H'.{max u₂ uMod}
      ((SheafOfModules.toSheaf.{uMod} O𝒞).obj F) (p + 1) W) :=
    isZero_sheafCohomology_chgUniv.{u₂, uMod, w, max u₂ uMod} J𝒞 _ _ _ h
  isZero_rightDerived_evaluation_of_isZero_H' J𝒞 O𝒞 W p F h'

end Bridge

end DCAG.Cohomology.ModuleDirectImageOnACover
