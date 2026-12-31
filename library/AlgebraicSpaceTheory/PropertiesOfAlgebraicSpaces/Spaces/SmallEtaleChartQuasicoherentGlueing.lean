/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartQuasicoherentGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartModuleGlueing

/-!
# Quasi-coherence of a module and of its restrictions to étale charts

An `𝒪_X`-module on an algebraic space `X` is quasi-coherent if and only if its restriction to every
étale chart of `X` is. A module is the same as a compatible family of modules on the charts, so a
quasi-coherent module is a compatible family of quasi-coherent ones ([Stacks, Tag 03LZ]).

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_forall_chartModuleRestriction`

## References

* [Stacks Project, Tag 03LZ](https://stacks.math.columbia.edu/tag/03LZ)
* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Quasi-coherence of the chartwise pullbacks -/

/-- For an étale morphism `f`, the module `f^*M` is quasi-coherent if and only if the restriction of
`M` along `f` is. -/
private theorem isQuasicoherentOnSite_modulePullback_iff {Y Z : AlgebraicSpaces B S hS}
    {f : Y ⟶ Z} (hf : IsEtale B S hS f.hom) (M : Modules.{u, u} B S hS Z.1 Z.2) :
    ((modulePullback B S hS f).obj M).IsQuasicoherentOnSite ↔
      ((etaleModulePullback B S hS f hf).obj M).IsQuasicoherentOnSite :=
  have e := (modulePullbackIsoEtaleModulePullback B S hS f hf).app M
  ⟨.of_iso e, .of_iso e.symm⟩

/-- The restriction of a quasi-coherent `𝒪_X`-module to an étale chart is quasi-coherent. -/
theorem isQuasicoherentOnSite_chartModuleRestriction (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (U : SmallEtale B S hS X.1) :
    ((chartModuleRestriction B S hS X U).obj M).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_modulePullback_iff B S hS (isEtale_chartToSpace B S hS X U) M).2
    (isQuasicoherentOnSite_etaleModulePullback B S hS _ (isEtale_chartToSpace B S hS X U) M hM)

/-- An `𝒪_X`-module is quasi-coherent if and only if its restriction to every étale chart of `X` is
(Stacks 03LZ, datum (1)). -/
@[stacks 03LZ "quasi-coherence of a module is quasi-coherence of its chartwise restrictions"]
theorem isQuasicoherentOnSite_iff_forall_chartModuleRestriction
    (M : Modules.{u, u} B S hS X.1 X.2) :
    M.IsQuasicoherentOnSite ↔
      ∀ U : SmallEtale B S hS X.1,
        ((chartModuleRestriction B S hS X U).obj M).IsQuasicoherentOnSite := by
  refine ⟨fun hM U ↦ isQuasicoherentOnSite_chartModuleRestriction B S hS X M hM U, fun h ↦ ?_⟩
  exact isQuasicoherentOnSite_of_forall_affine_chart B S hS M fun A _ ↦
    (isQuasicoherentOnSite_modulePullback_iff B S hS (isEtale_chartToSpace B S hS X A) M).1 (h A)

end AlgebraicGeometry.Space
