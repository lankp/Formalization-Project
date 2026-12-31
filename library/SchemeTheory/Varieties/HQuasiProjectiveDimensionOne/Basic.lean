/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HQuasiProjectiveDimensionOne/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.LimitsOfSchemes.SeparatedStage
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.Varieties.AmpleNoetherianDimensionOne.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Zero

/-!
# Separated schemes of dimension at most one over a field are H-quasi-projective

A separated scheme `X` of finite type over a field `k` whose topological Krull dimension is at
most one is H-quasi-projective over `k`: it admits a quasi-compact immersion into a projective
space `ℙⁿ_k` over `Spec k`. If `X` is moreover proper over `k`, then it is H-projective over `k`.

## Main results

* `DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_isAmple`: a quasi-compact morphism
  locally of finite type whose source has an ample invertible module is H-quasi-projective.
* `isHQuasiProjective_of_topologicalKrullDim_le_one`, in the same namespace: a separated scheme of
  finite type over a field of dimension at most one is H-quasi-projective.
* `isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one`, in the same namespace: a proper
  scheme over a field of dimension at most one is H-projective.

## References

* [Stacks Project, Tag 0A25](https://stacks.math.columbia.edu/tag/0A25)
* [Stacks Project, Tag 0A26](https://stacks.math.columbia.edu/tag/0A26)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
* [Stacks Project, Tag 09NZ](https://stacks.math.columbia.edu/tag/09NZ)
* [Stacks Project, Tag 0BCL](https://stacks.math.columbia.edu/tag/0BCL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.HQuasiProjectiveDimensionOne

/-! ### Ample invertible modules and H-quasi-projectivity -/

/-- A morphism `f : X ⟶ S` that is locally of finite type and quasi-compact, and whose source
carries an ample invertible module, is H-quasi-projective. -/
theorem isHQuasiProjective_of_isAmple {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (hL : DCAG.Ample.IsAmple X L)
    [LocallyOfFiniteType f] [QuasiCompact f] :
    AlgebraicGeometry.IsHQuasiProjective f := by
  obtain ⟨d₀, -, hd⟩ :=
    DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple f L hL
  obtain ⟨n, i, hi, hif, -⟩ := hd d₀ le_rfl
  have hif' : i ≫ (projectiveSpaceOver n S ↘ S) = f := by
    rwa [DCAG.HProjective.over_projectiveSpaceOver]
  have hic : QuasiCompact (i ≫ (projectiveSpaceOver n S ↘ S)) := by
    rw [hif']; infer_instance
  exact ⟨n, i, hi, DCAG.QuasiProjectiveCompactification.quasiCompact_of_comp_isSeparated i
    (projectiveSpaceOver n S ↘ S) inferInstance hic, hif⟩

/-! ### Schemes of dimension at most one over a field -/

/-- **[Stacks, Tag 0A25]** A separated scheme of finite type over a field `k` whose topological
Krull dimension is at most one is H-quasi-projective over `k`. -/
@[stacks 0A25]
theorem isHQuasiProjective_of_topologicalKrullDim_le_one
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim (X : Type u) ≤ 1) :
    AlgebraicGeometry.IsHQuasiProjective f := by
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  obtain ⟨L, _, hL⟩ :=
    DCAG.AmpleNoetherianDimensionOne.exists_isAmple_of_isNoetherian_of_topologicalKrullDim_le_one
      X hdim
  exact isHQuasiProjective_of_isAmple f L ((DCAG.AmpleBridge.isAmple_iff_isAmple X L).mpr hL)

/-! ### Proper schemes of dimension at most one over a field -/

/-- **[Stacks, Tag 0A26]** A proper scheme over a field `k` whose topological Krull dimension is at
most one is H-projective over `k`. -/
@[stacks 0A26]
theorem isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim (X : Type u) ≤ 1) :
    IsProjectiveMorphism f :=
  (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper (f := f)).mpr
    ⟨isHQuasiProjective_of_topologicalKrullDim_le_one f hdim, inferInstance⟩

end DCAG.HQuasiProjectiveDimensionOne
