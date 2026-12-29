/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Modification/InvertibleFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple

/-!
# Filtrations with invertible quotients after a modification

On an integral scheme `X` a finite locally free module `ℰ` of rank `r` acquires, after pullback
along a modification `f : X' ⟶ X`, a filtration of length `r` whose `r` successive quotients are
invertible `𝒪_{X'}`-modules, provided every finite locally free module of rank at least two on
an integral scheme admits a `DCAG.Divisors.BundleSplittingDatum`.

## Main results

* `DCAG.Divisors.isBirational_of_isOpenImmersion_factorization`: a morphism of irreducible
  schemes which a dominant open immersion factors through is birational.

## References

* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

open scoped ZeroObject

universe u

namespace DCAG.Divisors

/-! ### Modifications -/

/-- A morphism of irreducible schemes through which a dominant open immersion factors is
birational. -/
theorem isBirational_of_isOpenImmersion_factorization
    {U X Y : Scheme.{u}} [IrreducibleSpace U] [IrreducibleSpace X] [IrreducibleSpace Y]
    (i : U ⟶ X) (j : U ⟶ Y) (f : X ⟶ Y) [IsOpenImmersion i] [IsDominant i]
    [IsOpenImmersion j] [IsDominant j] (h : i ≫ f = j) : IsBirational f := by
  have hmap {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B] (g : A ⟶ B)
      [IsDominant g] : g (genericPoint A) = genericPoint B := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec B)
    simpa only [Set.image_univ, g.denseRange.closure_range] using
      (genericPoint_spec A).image g.continuous
  have hf : f (genericPoint X) = genericPoint Y := by
    rw [← hmap i, ← hmap j]
    exact congrArg (fun k : U ⟶ Y => k (genericPoint U)) h
  refine ⟨?_, ?_⟩
  · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    exact Set.bijOn_singleton.mpr hf
  · intro x hx
    have hx' : x = genericPoint X := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hx
    subst x
    rw [← hmap i]
    have hiso : IsIso ((i ≫ f).stalkMap (genericPoint U)) := by rw [h]; infer_instance
    rw [Scheme.Hom.stalkMap_comp] at hiso
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap (i (genericPoint U)))
      (i.stalkMap (genericPoint U)) inferInstance hiso

end DCAG.Divisors

end
