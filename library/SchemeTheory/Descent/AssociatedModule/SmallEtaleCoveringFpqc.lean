/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleCoveringFpqc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.TopologiesOnSchemes.Etale.JointlySurjectiveSieves

/-!
# Covering families of the final object of the small étale site

A covering family of the final object of the small étale site of a scheme `S` is, through the
structure morphisms, an fppf covering family of `S`, hence an fpqc covering family.

## Main definitions

* `AlgebraicGeometry.SmallEtale.coveringHypercover`: a family of objects of `S_étale`, as a family
  of schemes over `S`.

## Main results

* `AlgebraicGeometry.SmallEtale.exists_mem_range_structureMorphism_of_coversTop`: the structure
  morphisms of a covering family of the final object are jointly surjective on the points of `S`.
* `AlgebraicGeometry.SmallEtale.presieve₀_mem_fppfPrecoverage_coveringHypercover` and
  `AlgebraicGeometry.SmallEtale.presieve₀_mem_fpqcPrecoverage_coveringHypercover`: the family is an
  fppf and an fpqc covering family of `S`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 021B](https://stacks.math.columbia.edu/tag/021B)
* [Stacks Project, Tag 022C](https://stacks.math.columbia.edu/tag/022C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The structure morphisms of a covering family of the final object -/

/-- The unique morphism from an object of `S_étale` to the final object is, on underlying
schemes, the structure morphism of the object. -/
theorem toScheme_map_from_final (X : SmallEtale B S hS) :
    (toScheme B S hS).map ((finalIsTerminal B S hS).from X) = B.inclusion.map X.obj.hom :=
  congrArg (toScheme B S hS).map ((finalIsTerminal B S hS).hom_ext _
    (ObjectProperty.homMk (P := BigEtaleOver.IsEtaleOver B S hS)
      (Over.homMk (U := X.obj) (V := Over.mk (𝟙 (B.obj S hS))) X.obj.hom (by simp))))

/-- A family of objects of the small étale site of `S`, as a family of schemes over `S` with the
structure morphisms. -/
def coveringHypercover {I : Type w} (X : I → SmallEtale B S hS) :
    PreZeroHypercover.{w} S where
  I₀ := I
  X i := (toScheme B S hS).obj (X i)
  f i := B.inclusion.map (X i).obj.hom

/-- The structure morphisms of a covering family of the final object of `S_étale` are jointly
surjective on the points of `S`. -/
theorem exists_mem_range_structureMorphism_of_coversTop {I : Type w}
    (X : I → SmallEtale B S hS) (hX : (topology B S hS).CoversTop X)
    (x : (toScheme B S hS).obj (final B S hS)) :
    ∃ i, x ∈ Set.range (B.inclusion.map (X i).obj.hom) := by
  obtain ⟨W, g, ⟨i, ⟨h⟩⟩, y, hy⟩ :=
    exists_mem_arrows_mem_range B S hS (hX (final B S hS)) x
  refine ⟨i, (toScheme B S hS).map h y, ?_⟩
  have hg : (toScheme B S hS).map g =
      (toScheme B S hS).map h ≫ B.inclusion.map (X i).obj.hom := by
    rw [← toScheme_map_from_final]
    exact (congrArg _ ((finalIsTerminal B S hS).hom_ext _ _)).trans (Functor.map_comp _ _ _)
  rw [← hy, hg]
  exact (Scheme.Hom.comp_apply _ _ _).symm

/-- The members of `coveringHypercover` are flat. -/
instance flat_coveringHypercover_f {I : Type w} (X : I → SmallEtale B S hS) (i : I) :
    Flat ((coveringHypercover B S hS X).f i) :=
  inferInstanceAs (Flat (B.inclusion.map (X i).obj.hom))

/-- The members of `coveringHypercover` are locally of finite presentation. -/
instance locallyOfFinitePresentation_coveringHypercover_f {I : Type w}
    (X : I → SmallEtale B S hS) (i : I) :
    LocallyOfFinitePresentation ((coveringHypercover B S hS X).f i) :=
  inferInstanceAs (LocallyOfFinitePresentation (B.inclusion.map (X i).obj.hom))

/-! ### The family is an fppf, hence an fpqc, covering family -/

/-- A covering family of the final object of `S_étale` is an fppf covering family of `S`. -/
theorem presieve₀_mem_fppfPrecoverage_coveringHypercover {I : Type w}
    (X : I → SmallEtale B S hS) (hX : (topology B S hS).CoversTop X) :
    (coveringHypercover B S hS X).presieve₀ ∈ Scheme.fppfPrecoverage.{u} S :=
  (Scheme.ofArrows_mem_precoverage_iff (P := @Flat ⊓ @LocallyOfFinitePresentation)).mpr
    ⟨exists_mem_range_structureMorphism_of_coversTop B S hS X hX,
      fun i ↦ ⟨flat_coveringHypercover_f B S hS X i,
        locallyOfFinitePresentation_coveringHypercover_f B S hS X i⟩⟩

/-- A covering family of the final object of `S_étale` is an fpqc covering family of `S`. -/
theorem presieve₀_mem_fpqcPrecoverage_coveringHypercover {I : Type w}
    (X : I → SmallEtale B S hS) (hX : (topology B S hS).CoversTop X) :
    (coveringHypercover B S hS X).presieve₀ ∈ Scheme.fpqcPrecoverage.{u} S :=
  Scheme.fppfPrecoverage_le_fpqcPrecoverage _
    (presieve₀_mem_fppfPrecoverage_coveringHypercover B S hS X hX)

end AlgebraicGeometry.SmallEtale

end
