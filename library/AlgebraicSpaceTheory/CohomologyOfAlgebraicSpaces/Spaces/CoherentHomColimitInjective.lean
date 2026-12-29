/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleFactorThru
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitOverComplement
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModuleCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubquotientNoetherian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite

/-!
# Injectivity of the canonical map of Stacks 07UM

Let `X` be a Noetherian algebraic space over a scheme `S`, let `ℐ ⊆ 𝒪_X` be a quasi-coherent
sheaf of ideals, let `U = X ∖ V(ℐ)` be its open complement, let `𝒢` be a coherent `𝒪_X`-module
and let `ℱ` be a quasi-coherent `𝒪_X`-module.  This file proves that the canonical map

`colim_n Hom_{𝒪_X}(ℐⁿ 𝒢, ℱ) ⟶ Hom_{𝒪_U}(𝒢|_U, ℱ|_U)`

built in `AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitOverComplement`
is
**injective**.

An element of the colimit is represented by some `φ : ℐⁿ 𝒢 ⟶ ℱ`, and it is zero as soon as `φ`
is killed by a deeper step `ℐⁿ⁺ᵏ 𝒢` of the filtration.  If the restriction of `φ` to `U`
vanishes then the image of `φ` is a coherent submodule of `ℱ` with no nonzero sections over any
chart of `U`, hence is supported in `V(ℐ)`; by [Stacks, Tag 07UK] some power `ℐᵏ` annihilates it,
and then `φ` vanishes on `ℐⁿ⁺ᵏ 𝒢` because a section of `ℐⁿ⁺ᵏ 𝒢` lies in `ℐᵏ · (ℐⁿ 𝒢)`.

## Main results

**No `@[stacks 07UM]` attribute is placed here.**  Tag 07UM asserts that the canonical map is
*bijective*, and only injectivity is proved here; surjectivity is
`AlgebraicGeometry.Space.canonicalMapToHomRestrict_surjective` of
`CohomologyOfAlgebraicSpaces/Spaces/CoherentHomColimitChartDescent.lean`, and the
attribute sits on the covering set of both clauses,
`AlgebraicGeometry.Space.canonicalMapToHomRestrict_bijective` of
`StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitBijective.lean`.

## Implementation notes

**Equations are passed as arguments, never rewritten.**  For `M : Modules _ _ _ X.1 X.2` the
type `M.val` carries the category instance of `smallEtaleRingedSite`, while the restriction
functor to `U` produces the — definitionally equal, but not syntactically equal — instance
`ObjectProperty.FullSubcategory.category (IsEtaleChart …)`.  Supplying a term across the two
works, but `rewrite` runs at `implicit` transparency and fails with a spurious "did not find an
occurrence of the pattern" together with an application type mismatch inside `restrFun`.  So
equalities of submodules and of morphisms are transported by `congrArg … |>.le` / `.ge` and by
the `.le` / `.ge` projections of lemmas such as `PresheafOfModules.Submodule.range_obj`, and must
stay that way.

**Concrete submodules are never projected, and the ambient submodule is implicit.**  Spelling out
a submodule of a sheaf of modules in a goal forces `sheafifySubmodule`, `sInf` and
`completeLatticeOfInf` to unfold, which exhausts the heartbeat budget.  Every membership step is
therefore pushed into a small lemma taking the submodule as a *variable*
(`mem_presheafIdealSmul_top`, `mem_idealPowSmul_top`), and the ambient
submodule of `mem_of_ι_app_homOfLE_app` and `mem_of_ι_app_factorThru_app` is implicit so that it
is inferred from the supplied hypothesis rather than unified against the goal.  For the same
reason the passage from `ℐⁿ⁺ᵏ 𝒢` to `ℐᵏ · (ℐⁿ 𝒢)` is split into four declarations: the heartbeat
budget is per declaration, and a single combined version failed as a kernel deterministic
timeout.  Do not merge them.

## References

* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 07UK](https://stacks.math.columbia.edu/tag/07UK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe w v₁ u₁ u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)

/-- A chart `W` of `X` whose structure morphism factors through the open subspace `U = X ∖ V(ℐ)`
is the chart of `X` underlying a chart of `U`. -/
private theorem exists_pc_eq_of_factor {W : SmallEtale B S hS X.1}
    (k : yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W) ⟶
      (idealComplementSubfunctor B S hS X I).toFunctor)
    (hk : k ≫ (idealComplementSubfunctor B S hS X I).ι = W.1.hom) :
    ∃ V' : SmallEtale B S hS (idealComplement B S hS X I).1, pc B S hS X I V' = W := by
  have hEtaleRespectsIso : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @AlgebraicGeometry.Etale.{u})
  have hRespectsIso : MorphismProperty.RespectsIso
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)
  have hk2 : k ≫ (idealComplementι B S hS X I).hom = W.1.hom := hk
  have hk' : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf k := by
    refine MorphismProperty.relative_of_comp_mono yoneda _ k
      (idealComplementSubfunctor B S hS X I).ι ?_
    rw [hk]
    exact W.2
  refine ⟨⟨CostructuredArrow.mk k, hk'⟩, ?_⟩
  refine ObjectProperty.FullSubcategory.ext ?_
  change CostructuredArrow.mk (k ≫ (idealComplementι B S hS X I).hom) = W.obj
  rw [hk2]
  exact (CostructuredArrow.eq_mk W.obj).symm

/-! #### Charts of `X` lying over a chart of `U` -/

/-- **A chart of `X` admitting a morphism to the chart of `X` underlying a chart of
`U = X ∖ V(ℐ)` is itself the chart of `X` underlying a chart of `U`.** -/
theorem exists_pc_eq {V : SmallEtale B S hS (idealComplement B S hS X I).1}
    {W : SmallEtale B S hS X.1} (g : W ⟶ pc B S hS X I V) :
    ∃ V' : SmallEtale B S hS (idealComplement B S hS X I).1, pc B S hS X I V' = W :=
  exists_pc_eq_of_factor B S hS X I (yoneda.map g.hom.left ≫ V.1.hom)
    ((Category.assoc _ _ _).trans (CostructuredArrow.w g.hom))

/-! #### The image of a morphism out of `ℐⁿ 𝒢` -/

/-! #### Vanishing over `U` and the key annihilation statement -/

end AlgebraicGeometry.Space

end
