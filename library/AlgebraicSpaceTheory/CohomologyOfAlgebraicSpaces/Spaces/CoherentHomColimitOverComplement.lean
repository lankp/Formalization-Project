/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitOverComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme

/-!
# Morphisms `ℐⁿ 𝒢 ⟶ ℱ` over the complement of `V(ℐ)`

Let `ℐ` be a sheaf of ideals on an algebraic space `X`, `U = X ∖ V(ℐ)`, and `𝒢`, `ℱ` modules on `X`.
Over `U` the inclusion `ℐⁿ 𝒢 ⟶ 𝒢` is an isomorphism, so a morphism `ℐⁿ 𝒢 ⟶ ℱ` restricts to a
morphism `𝒢|_U ⟶ ℱ|_U`.

## Main definitions

* `idealComplement`, `idealComplementι`: the open subspace `U` and its inclusion.
* `restrictToIdealComplement`: restriction of modules to `U`.
* `pc`: a chart of `U`, as a chart of `X`.
* `idealPowRestrictIso`: `(ℐⁿ 𝒢)|_U ≅ 𝒢|_U`.
* `homRestrict`: the morphism `𝒢|_U ⟶ ℱ|_U` of a morphism `ℐⁿ 𝒢 ⟶ ℱ`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)

/-! ### The open complement `U = X ∖ V(ℐ)` -/

/-- The open subspace `U = X ∖ V(ℐ)`, as a subfunctor of `X`. -/
def idealComplementSubfunctor : Subfunctor X.1 :=
  openSubspaceOfPoints B S hS X.1 (idealUnitLocus B S hS X I)

/-- The complement of `V(ℐ)` is an open subspace of `X`. -/
theorem isOpenSubspace_idealComplementSubfunctor :
    IsOpenSubspace B S hS (idealComplementSubfunctor B S hS X I) :=
  isOpenSubspace_openSubspaceOfPoints B S hS X.2 _ (isOpen_idealUnitLocus B S hS X I)

/-- `U = X ∖ V(ℐ)` as an algebraic space over `S`. -/
def idealComplement : AlgebraicSpaces B S hS :=
  ⟨(idealComplementSubfunctor B S hS X I).toFunctor,
    (isOpenSubspace_idealComplementSubfunctor B S hS X I).1⟩

/-- The open immersion `j : U ⟶ X` of the complement of `V(ℐ)`. -/
def idealComplementι : idealComplement B S hS X I ⟶ X :=
  ObjectProperty.homMk (idealComplementSubfunctor B S hS X I).ι

/-- The inclusion of the complement of `V(ℐ)` is étale. -/
theorem isEtale_idealComplementι :
    IsEtale B S hS (idealComplementι B S hS X I).hom :=
  Space.isEtale_of_isOpenImmersion B S hS
    (isOpenSubspace_idealComplementSubfunctor B S hS X I).2

/-- Restriction of `𝒪_X`-modules to `U = X ∖ V(ℐ)`, along the open immersion `j : U ⟶ X`. -/
def restrictToIdealComplement :
    Modules.{u, u} B S hS X.1 X.2 ⥤
      Modules.{u, u} B S hS (idealComplement B S hS X I).1
        (idealComplement B S hS X I).2 :=
  etaleModulePullback B S hS (idealComplementι B S hS X I)
    (isEtale_idealComplementι B S hS X I)

/-- A chart of `U = X ∖ V(ℐ)`, as a chart of `X`. -/
abbrev pc (V : SmallEtale B S hS (idealComplement B S hS X I).1) :
    SmallEtale B S hS X.1 :=
  (smallEtalePostcomp B S hS (idealComplementι B S hS X I)
    (isEtale_idealComplementι B S hS X I)).obj V

/-! ### `ℐⁿ 𝒢` and `𝒢` agree over `U` -/

/-- The points of a chart of `U = X ∖ V(ℐ)` lie in the unit locus of `ℐ`. -/
theorem mem_idealUnitLocus_pc
    (V : SmallEtale B S hS (idealComplement B S hS X I).1)
    (y : points B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (pc B S hS X I V)))) :
    pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (pc B S hS X I V)))
        (pc B S hS X I V).1.hom y ∈ idealUnitLocus B S hS X I := by
  have h2 : pointsMap B S hS (idealComplement B S hS X I).1
      (idealComplementι B S hS X I).hom
      (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS (idealComplement B S hS X I).1).obj V))
        V.1.hom y) ∈ idealUnitLocus B S hS X I :=
    (range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X.1)
      (idealUnitLocus B S hS X I)).le ⟨_, rfl⟩
  change pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS (idealComplement B S hS X I).1).obj V))
      (V.1.hom ≫ (idealComplementι B S hS X I).hom) y ∈ idealUnitLocus B S hS X I
  rw [pointsMap_comp]
  exact h2

/-- The charts on which `ℐ` is the unit ideal cover every chart of `U = X ∖ V(ℐ)`. -/
private theorem unitSieve_mem_topology
    (V : SmallEtale B S hS (idealComplement B S hS X I).1) :
    unitSieve B S hS X I (pc B S hS X I V) ∈
      SmallEtale.topology B S hS X.1 (pc B S hS X I V) := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro x
  obtain ⟨y, hy⟩ := surjective_pointsToScheme B S hS
    ((SmallEtale.toOver B S hS X.1).obj (pc B S hS X I V)) x
  obtain ⟨W, g, hW, w, hw⟩ := (mem_idealUnitLocus_iff_exists_over B S hS X I
    (pc B S hS X I V) y).1 (mem_idealUnitLocus_pc B S hS X I V y)
  refine ⟨W, g, hW, pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj W) w, ?_⟩
  rw [← pointsToScheme_pointsMap_yoneda, hw]
  exact hy

/-- Over a chart on which `ℐ` is the unit ideal every section of `𝒢` is a section of `ℐⁿ 𝒢`. -/
private theorem map_mem_idealPowSubmodule_of_eq_top (n : ℕ)
    (G : Modules.{u, u} B S hS X.1 X.2) {W₀ Y : SmallEtale B S hS X.1} (g : Y ⟶ W₀)
    (hY : I.obj (op Y) = ⊤) (z : G.val.obj (op W₀)) :
    G.val.map g.op z ∈ (idealPowSubmodule I n G).obj (op Y) := by
  have hring : DCAG.Sites.ringSectionIdeal I (op Y) = ⊤ := hY
  have hle := DCAG.Sites.pow_smul_le_idealPowSmul (M := G) I n ⊤ (op Y)
  rw [hring, Ideal.top_pow, Submodule.top_smul] at hle
  exact hle (mem_top_submodule_obj B S hS X.1 X.2 G (W := op Y) (G.val.map g.op z))

/-- Over a chart of `U = X ∖ V(ℐ)` the submodule `ℐⁿ 𝒢` is all of `𝒢`. -/
theorem idealPowSubmodule_obj_pc_eq_top (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS (idealComplement B S hS X I).1) :
    (idealPowSubmodule I n G).obj (op (pc B S hS X I V)) = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ (idealPowSubmodule I n G).isSheaf z ?_
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (unitSieve_mem_topology B S hS X I V)
  intro Y g hg
  exact map_mem_idealPowSubmodule_of_eq_top B S hS X I n G g hg z

/-- Every section of `𝒢` over an étale chart of `U = X ∖ V(ℐ)` lies in `ℐⁿ 𝒢`. -/
theorem mem_idealPowSubmodule_pc (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS (idealComplement B S hS X I).1)
    (z : G.val.obj (op (pc B S hS X I V))) :
    z ∈ (idealPowSubmodule I n G).obj (op (pc B S hS X I V)) := by
  rw [idealPowSubmodule_obj_pc_eq_top B S hS X I n G V]
  exact Submodule.mem_top

/-- The restriction to `U` of the inclusion `ℐⁿ 𝒢 ⟶ 𝒢` is bijective on sections. -/
theorem bijective_restrictToIdealComplement_map_idealPowModuleι (n : ℕ)
    (G : Modules.{u, u} B S hS X.1 X.2)
    (V : (SmallEtale B S hS (idealComplement B S hS X I).1)ᵒᵖ) :
    Function.Bijective
      ((((restrictToIdealComplement B S hS X I).map
        (idealPowModuleι I n G)).val.app V).hom) :=
  ⟨fun _ _ hab ↦ Subtype.ext hab,
    fun z ↦ ⟨⟨z, mem_idealPowSubmodule_pc B S hS X I n G V.unop z⟩, rfl⟩⟩

/-- The restriction to `U` of the inclusion `ℐⁿ 𝒢 ⟶ 𝒢` is an isomorphism. -/
instance isIso_restrictToIdealComplement_map_idealPowModuleι (n : ℕ)
    (G : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G)) := by
  have hall : ∀ V, IsIso (((SheafOfModules.forget
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (idealComplement B S hS X I).1
          (idealComplement B S hS X I).2).O)) ⋙ PresheafOfModules.toPresheaf _).map
      ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G))).app V) := by
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_restrictToIdealComplement_map_idealPowModuleι B S hS X I n G V
  have : IsIso ((SheafOfModules.forget
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (idealComplement B S hS X I).1
          (idealComplement B S hS X I).2).O)) ⋙ PresheafOfModules.toPresheaf _).map
      ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G))) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)

/-- The isomorphism `(ℐⁿ 𝒢)|_U ≅ 𝒢|_U` for `U = X ∖ V(ℐ)`. -/
def idealPowRestrictIso (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2) :
    (restrictToIdealComplement B S hS X I).obj (idealPowModule I n G) ≅
      (restrictToIdealComplement B S hS X I).obj G :=
  asIso ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G))

/-- The isomorphism `(ℐⁿ 𝒢)|_U ≅ 𝒢|_U` is the restriction of the inclusion of `ℐⁿ 𝒢` in `𝒢`. -/
@[simp] theorem idealPowRestrictIso_hom (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2) :
    (idealPowRestrictIso B S hS X I n G).hom =
      (restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G) := rfl

/-! ### The restriction of a morphism `ℐⁿ 𝒢 ⟶ ℱ` -/

/-- The morphism `𝒢|_U ⟶ ℱ|_U` of a morphism `ℐⁿ 𝒢 ⟶ ℱ`: the inverse of `(ℐⁿ 𝒢)|_U ≅ 𝒢|_U` followed
by the restriction. -/
def homRestrict {G F : Modules.{u, u} B S hS X.1 X.2} {n : ℕ}
    (φ : idealPowModule I n G ⟶ F) :
    (restrictToIdealComplement B S hS X I).obj G ⟶
      (restrictToIdealComplement B S hS X I).obj F :=
  (idealPowRestrictIso B S hS X I n G).inv ≫ (restrictToIdealComplement B S hS X I).map φ

end AlgebraicGeometry.Space

end
