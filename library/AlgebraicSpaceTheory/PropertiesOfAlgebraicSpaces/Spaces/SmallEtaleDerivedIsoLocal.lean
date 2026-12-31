/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedIsoLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestrictionExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale

/-!
# Isomorphisms of the derived category are étale local

Let `(V_i ⟶ Y)` be a covering of an algebraic space by étale charts.

## Main results

* `AlgebraicGeometry.Space.isIso_of_isIso_smallEtaleDerivedModulePullback_chartToSpace`: a morphism
  of `D(𝒪_Y)` is an isomorphism if its derived pullbacks to all `V_i` are.
* `AlgebraicGeometry.Space.isGE_of_isGE_smallEtaleDerivedModulePullback_chartToSpace`: an object of
  `D(𝒪_Y)` has no cohomology in degrees `< n` if this holds for its derived pullbacks to all `V_i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of `𝒪_Y`-modules is an isomorphism if its restrictions to a covering by étale charts
are. -/
theorem isIso_of_isIso_modulePullback_chartToSpace {Y : AlgebraicSpaces B S hS} {ι : Type*}
    {V : ι → SmallEtale B S hS Y.1} (hV : (SmallEtale.topology B S hS Y.1).CoversTop V)
    {M N : Modules.{u, u} B S hS Y.1 Y.2} (φ : M ⟶ N)
    (h : ∀ i, IsIso ((modulePullback B S hS (chartToSpace B S hS Y (V i))).map φ)) :
    IsIso φ := by
  refine DCAG.SheafOfModules.isIso_of_isIso_overFunctor_map hV φ fun i ↦ ?_
  have hi : IsIso ((chartModuleRestriction B S hS Y (V i)).map φ) := h i
  have h₁ : IsIso ((SheafOfModules.overFunctor (structureRingSheaf B S hS Y) (V i) ⋙
      chartModuleSliceReindex B S hS Y (V i)).map φ) :=
    (NatIso.isIso_map_iff (chartModuleRestrictionSliceIso B S hS Y (V i)) φ).1 hi
  have : (chartModuleSliceReindex B S hS Y (V i)).ReflectsIsomorphisms := by
    rw [← chartModuleSliceEquiv_functor]
    infer_instance
  have : IsIso ((chartModuleSliceReindex B S hS Y (V i)).map
      ((SheafOfModules.overFunctor (structureRingSheaf B S hS Y) (V i)).map φ)) := h₁
  exact isIso_of_reflects_iso ((SheafOfModules.overFunctor (structureRingSheaf B S hS Y)
    (V i)).map φ) (chartModuleSliceReindex B S hS Y (V i))

/-- A morphism of `D(𝒪_Y)` is an isomorphism if its derived pullbacks to a covering by étale charts
are. -/
theorem isIso_of_isIso_smallEtaleDerivedModulePullback_chartToSpace {Y : AlgebraicSpaces B S hS}
    {ι : Type*} {V : ι → SmallEtale B S hS Y.1}
    (hV : (SmallEtale.topology B S hS Y.1).CoversTop V)
    {K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    (φ : K ⟶ L)
    (h : ∀ i, IsIso ((smallEtaleDerivedModulePullback B S hS
      (chartToSpace B S hS Y (V i))).map φ)) :
    IsIso φ := by
  rw [DerivedCategory.isIso_iff]
  intro n
  refine isIso_of_isIso_modulePullback_chartToSpace B S hS hV _ fun i ↦ ?_
  let a := chartToSpace B S hS Y (V i)
  let ha := isEtale_chartToSpace B S hS Y (V i)
  have : (etaleModulePullback.{u, u} B S hS a ha).Additive :=
    etaleModulePullback_additive B S hS a ha
  have : PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS a ha) :=
    preservesFiniteLimits_etaleModulePullback B S hS a ha
  have : PreservesFiniteColimits (etaleModulePullback.{u, u} B S hS a ha) :=
    preservesFiniteColimits_etaleModulePullback B S hS a ha
  have h₁ : IsIso ((etaleModulePullback.{u, u} B S hS a ha).mapDerivedCategory.map φ) :=
    (NatIso.isIso_map_iff (smallEtaleDerivedModulePullbackIsoEtale B S hS a ha) φ).1 (h i)
  rw [DerivedCategory.isIso_iff] at h₁
  let φ' : (show DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) from K) ⟶
      (show DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) from L) := φ
  have h₂ : IsIso ((etaleModulePullback.{u, u} B S hS a ha).map
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) n).map φ')) :=
    (Functor.isIso_homologyFunctor_map_mapDerivedCategory_map_iff
      (C₁ := Modules.{u, u} B S hS Y.1 Y.2)
      (C₂ := Modules.{u, u} B S hS (chartSpace B S hS Y (V i)).1 (chartSpace B S hS Y (V i)).2)
      (etaleModulePullback.{u, u} B S hS a ha) φ' n).1 (h₁ n)
  exact (NatIso.isIso_map_iff (modulePullbackIsoEtaleModulePullback B S hS a ha) _).2 h₂

/-- An `𝒪_Y`-module is zero if its restrictions to a covering by étale charts are. -/
theorem isZero_of_isZero_modulePullback_chartToSpace {Y : AlgebraicSpaces B S hS} {ι : Type*}
    {V : ι → SmallEtale B S hS Y.1} (hV : (SmallEtale.topology B S hS Y.1).CoversTop V)
    (M : Modules.{u, u} B S hS Y.1 Y.2)
    (h : ∀ i, IsZero ((modulePullback B S hS (chartToSpace B S hS Y (V i))).obj M)) :
    IsZero M := by
  have hiso : IsIso (0 : M ⟶ M) := by
    refine isIso_of_isIso_modulePullback_chartToSpace B S hS hV _ fun i ↦ ?_
    rw [(h i).eq_of_src ((modulePullback B S hS (chartToSpace B S hS Y (V i))).map 0) (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  have h0 : 𝟙 M = (0 : M ⟶ M) ≫ inv (0 : M ⟶ M) := (IsIso.hom_inv_id _).symm
  rw [zero_comp] at h0
  exact h0

/-- An object of `D(𝒪_Y)` has no cohomology in degrees `< n` if this holds for its derived pullbacks
to a covering by étale charts. -/
theorem isGE_of_isGE_smallEtaleDerivedModulePullback_chartToSpace {Y : AlgebraicSpaces B S hS}
    {ι : Type*} {V : ι → SmallEtale B S hS Y.1}
    (hV : (SmallEtale.topology B S hS Y.1).CoversTop V)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (n : ℤ)
    (h : ∀ i, ((smallEtaleDerivedModulePullback B S hS
      (chartToSpace B S hS Y (V i))).obj K).IsGE n) :
    K.IsGE n := by
  rw [DerivedCategory.isGE_iff]
  intro m hm
  refine isZero_of_isZero_modulePullback_chartToSpace B S hS hV _ fun i ↦ ?_
  let a := chartToSpace B S hS Y (V i)
  let ha := isEtale_chartToSpace B S hS Y (V i)
  have : (etaleModulePullback.{u, u} B S hS a ha).Additive :=
    etaleModulePullback_additive B S hS a ha
  have : PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS a ha) :=
    preservesFiniteLimits_etaleModulePullback B S hS a ha
  have : PreservesFiniteColimits (etaleModulePullback.{u, u} B S hS a ha) :=
    preservesFiniteColimits_etaleModulePullback B S hS a ha
  let K' : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) := K
  have h₂ : IsZero ((DerivedCategory.homologyFunctor _ m).obj
      ((etaleModulePullback.{u, u} B S hS a ha).mapDerivedCategory.obj K')) :=
    ((DerivedCategory.isGE_iff _ n).1 (h i) m hm).of_iso
      ((DerivedCategory.homologyFunctor _ m).mapIso
        ((smallEtaleDerivedModulePullbackIsoEtale B S hS a ha).app K).symm)
  have h₃ : IsZero ((etaleModulePullback.{u, u} B S hS a ha).obj
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) m).obj K')) :=
    h₂.of_iso (((etaleModulePullback.{u, u} B S hS a ha).mapDerivedCategoryHomologyIso m).app
      K').symm
  exact h₃.of_iso ((modulePullbackIsoEtaleModulePullback B S hS a ha).app _)

end AlgebraicGeometry.Space
