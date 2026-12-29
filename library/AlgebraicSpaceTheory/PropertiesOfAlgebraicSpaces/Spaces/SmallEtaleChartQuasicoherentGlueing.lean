/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartQuasicoherentGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartModuleGlueing
import Preliminaries.Tags.StacksAttribute

/-!
# Chartwise glueing data for quasi-coherent modules on an algebraic space

Stacks 03LZ refines the chartwise description of Stacks 03LY to quasi-coherent modules: a
quasi-coherent `𝒪_X`-module on an algebraic space `X` is given by a *quasi-coherent*
`𝒪_U`-module `F_U` on the small étale site of every étale scheme chart `U` of `X`, transition
isomorphisms `c_f : f^*F_U ≅ F_V` along the chartwise pullbacks, and the cocycle condition
`c_g ∘ g^*c_f = c_{g ≫ f}`.

Every morphism of the small étale site of `X` represents an étale morphism of algebraic spaces,
so the quasi-coherence input of Stacks 03GA is needed only for étale morphisms, where it holds
unconditionally: along an étale morphism the pullback of modules of Stacks 03LU is restriction
of sections, by Stacks 03LW.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_forall_chartModuleRestriction`: an
  `𝒪_X`-module is quasi-coherent exactly when its restriction to every étale scheme chart is.

## Where the equivalence of Stacks 03LZ is proved

Not proved here is the equivalence between `AlgebraicGeometry.Space.QuasicoherentSheaves` and
`AlgebraicGeometry.Space.QuasicoherentChartModuleGlueingData`.  What is proved here is the
*functor* between them, `AlgebraicGeometry.Space.quasicoherentChartModuleGlueingFunctor`, the
canonical chartwise description of Stacks 03LY cut down to the quasi-coherent objects on both
sides.

The equivalence is
`AlgebraicGeometry.Space.quasicoherentChartModuleGlueingEquivalence` in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartQuasicoherentGlueingEquivalence.lean`, and
the results here are what it is assembled from:
`isQuasicoherentOnSite_iff_forall_chartModuleRestriction` says the quasi-coherence conditions on
the two sides correspond — in the form
`AlgebraicGeometry.Space.inverseImage_isChartwiseQuasicoherent` — the instance below says the
chartwise condition is closed under isomorphism, and
`CategoryTheory.Equivalence.congrFullSubcategory` cuts the equivalence of Stacks 03LY
(`AlgebraicGeometry.Space.chartModuleGlueingEquivalence`) down to the quasi-coherent objects on
both sides, which is Stacks 03LZ.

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

/-- Along an étale morphism of algebraic spaces, the pullback of a module is quasi-coherent
exactly when its étale restriction is, the two being isomorphic by Stacks 03LW. -/
private theorem isQuasicoherentOnSite_modulePullback_iff {Y Z : AlgebraicSpaces B S hS}
    {f : Y ⟶ Z} (hf : IsEtale B S hS f.hom) (M : Modules.{u, u} B S hS Z.1 Z.2) :
    ((modulePullback B S hS f).obj M).IsQuasicoherentOnSite ↔
      ((etaleModulePullback B S hS f hf).obj M).IsQuasicoherentOnSite :=
  have e := (modulePullbackIsoEtaleModulePullback B S hS f hf).app M
  ⟨.of_iso e, .of_iso e.symm⟩

/-- The restriction of a quasi-coherent `𝒪_X`-module to an étale scheme chart of `X` is
quasi-coherent. -/
theorem isQuasicoherentOnSite_chartModuleRestriction (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (U : SmallEtale B S hS X.1) :
    ((chartModuleRestriction B S hS X U).obj M).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_modulePullback_iff B S hS (isEtale_chartToSpace B S hS X U) M).2
    (isQuasicoherentOnSite_etaleModulePullback B S hS _ (isEtale_chartToSpace B S hS X U) M hM)

/-- **Stacks 03LZ.** An `𝒪_X`-module is quasi-coherent exactly when its restriction to every
étale scheme chart of `X` is quasi-coherent: the chartwise family of restrictions of a module
satisfies datum (1) of Stacks 03LZ precisely for the quasi-coherent modules. -/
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

end
