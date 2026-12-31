/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/UnitQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.PullbackSectionsSheaf.HomPresheaf
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.QuasiCoherent.DescentData
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.SectionsPullbackComparison.Comparison
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection

/-!
# Sections of the pullback to an open subscheme

For an open `U` of a scheme `S` and a sheaf of modules `𝓕` on `S`, the sections of `𝓕` over `U` are
the global sections of the pullback of `𝓕` to the open subscheme `U`.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.toOver`: the functor from the big fppf category over `S` to the
  category of schemes over `S`.

## Main results

* `CategoryTheory.Adjunction.unit_comp_map_unit_comp`: the unit of a composite adjunction followed
  by the image of a morphism.
* `CategoryTheory.Adjunction.isIso_unit_app_of_isIso_unit_app`: the units of two left adjoints of
  the same functor are isomorphisms at the same objects.
* `AlgebraicGeometry.isIso_pullbackSectionHom_ι`: the pullback of sections to an open subscheme is
  bijective.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe v₁ v₂ v₃ w₁ w₂ w₃ u

namespace CategoryTheory

namespace Adjunction

variable {C : Type w₁} [Category.{v₁} C] {D : Type w₂} [Category.{v₂} D]
  {E : Type w₃} [Category.{v₃} E] {LP : C ⥤ D} {RP : D ⥤ C} {LS : D ⥤ E} {RS : E ⥤ D}

/-- Let `LP ⊣ RP` and `LS ⊣ RS` be adjunctions and let `c : LP.obj X ⟶ Q` have the transpose
`su`. The unit of the composite adjunction at `X`, followed by the image of `c`, is `su` followed
by the image under `RP` of the unit of `LS ⊣ RS` at `Q`. -/
theorem unit_comp_map_unit_comp (adjP : LP ⊣ RP) (adjS : LS ⊣ RS) (X : C) {Q : D}
    (c : LP.obj X ⟶ Q) {su : X ⟶ RP.obj Q} (hc : adjP.unit.app X ≫ RP.map c = su) :
    (adjP.unit.app X ≫ RP.map (adjS.unit.app (LP.obj X))) ≫ RP.map (RS.map (LS.map c)) =
      su ≫ RP.map (adjS.unit.app Q) := by
  rw [Category.assoc, ← RP.map_comp, adjS.unit_naturality c, RP.map_comp, ← Category.assoc, hc]

/-- If the unit of `L' ⊣ R` is an isomorphism at `X`, then so is the unit of `L ⊣ R`. -/
theorem isIso_unit_app_of_isIso_unit_app {L L' : C ⥤ D} {R : D ⥤ C} (adj1 : L ⊣ R)
    (adj2 : L' ⊣ R) (X : C) (h : IsIso (adj2.unit.app X)) : IsIso (adj1.unit.app X) :=
  IsIso.of_isIso_fac_right (unit_leftAdjointUniq_hom_app adj1 adj2 X)

end Adjunction

end CategoryTheory

namespace AlgebraicGeometry

/-- The restriction map of a sheaf of modules between two equal opens is an isomorphism. -/
theorem Scheme.Modules.isIso_presheaf_map_of_eq {X : Scheme.{u}} (M : X.Modules)
    {V W : X.Opens} (h : V ≤ W) (hVW : W = V) : IsIso (M.presheaf.map (homOfLE h).op) := by
  rw [Subsingleton.elim (homOfLE h) (eqToHom hVW.symm), eqToHom_op]
  infer_instance

/-- For an open `U` of `S`, the unit `𝓕 ⟶ ι_* ι^* 𝓕` for the inclusion `ι : U ⟶ S` is an
isomorphism on the sections over `U`. -/
theorem Scheme.Modules.isIso_unit_app_app_ι {S : Scheme.{u}} (F : S.Modules)
    (U : S.Opens) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app U) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction U.ι)
    (Scheme.Modules.pullbackPushforwardAdjunction U.ι) F, Scheme.Modules.Hom.comp_app]
  have h2 : IsIso (((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app U) := by
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    exact F.isIso_presheaf_map_of_eq _ (by simp)
  exact IsIso.comp_isIso

/-- For an open `U` of `S` with inclusion `ι : U ⟶ S`, the pullback of sections
`Γ(𝓕, U) ⟶ Γ(ι^* 𝓕, ⊤)` is an isomorphism. -/
theorem isIso_pullbackSectionHom_ι {S : Scheme.{u}} (F : S.Modules) (U : S.Opens) :
    IsIso (pullbackSectionHom U.ι F U ⊤ (Scheme.Opens.top_le_ι_preimage le_rfl)) := by
  have h1 := Scheme.Modules.isIso_unit_app_app_ι F U
  have h4 := Scheme.Modules.isIso_presheaf_map_of_eq ((Scheme.Modules.pullback U.ι).obj F)
    (Scheme.Opens.top_le_ι_preimage (V := U) (U := U) le_rfl) (by simp)
  have b1 := ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app U)
  have b2 := ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullback U.ι).obj F).presheaf.map
        (homOfLE (Scheme.Opens.top_le_ι_preimage (V := U) (U := U) le_rfl)).op)
  exact (ConcreteCategory.isIso_iff_bijective _).2 (b2.comp b1)

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from the big fppf category over `S` to the category of schemes over `S`. It is an
abbreviation, so that instances for `Over.post` apply. -/
abbrev toOver : BigFppfOver B S hS ⥤ Over S :=
  Over.post (X := B.obj hS) B.inclusion

/-- The functor from the big fppf category over `S` to the category of schemes over `S` preserves
fibre products. -/
instance preservesPullbacks_toOver :
    PreservesLimitsOfShape WalkingCospan (toOver B S hS) := by
  have : PreservesLimitsOfShape WalkingCospan (toOver B S hS ⋙ Over.forget S) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (toScheme B S hS))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget S)

end BigFppfOver

end AlgebraicGeometry

end
