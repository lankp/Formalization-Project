/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CommonDegreeTwist/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenCover
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic

/-!
# A common-degree cover makes the divisible twists invertible

Let `S` be a graded ring and `Y` an open of `Proj(S)` with a finite cover by standard opens `D₊(f)`,
every `f` homogeneous of one positive degree `d`. Then `Y` lies in the invertible locus `W_d`, and
the restriction of `𝒪(dn)` to `Y` is invertible for every integer `n`.

## Main results

* `DCAG.AlgebraicGeometry.CommonDegreeTwist.le_whereInvertible`: An open covered by standard opens
  of homogeneous elements of one degree `d` is contained in the invertible locus `W_d` ([Stacks, Tag
  01MW (1)]).
* `DCAG.AlgebraicGeometry.CommonDegreeTwist.isInvertible_restrict_twistingSheaf_mul_degree`: On an
  open covered by standard opens of homogeneous elements of one degree `d`, the twists `𝒪(dn)` are
  invertible ([Stacks, Tag 01MW (2)]).

## References

* [Stacks Project, Lemma 27.14.1 (Tag 01MW)](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.CommonDegreeTwist

universe u

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- An open covered by standard opens of homogeneous elements of one degree `d` is contained in the
invertible locus `W_d` ([Stacks, Tag 01MW (1)]). -/
theorem le_whereInvertible (Y : (AlgebraicGeometry.Proj 𝒜).Opens)
    (c : AlgebraicGeometry.Proj.CommonDegreeCover 𝒜 Y) :
    Y ≤ ProjInvertibleLocus.whereInvertible 𝒜 c.degree := by
  rw [GoodOpenClose.whereInvertible_eq_iSup_basicOpen_mul 𝒜 c.degree]
  calc
    Y = ⨆ f ∈ c.sections, AlgebraicGeometry.Proj.basicOpen 𝒜 f ⊓ Y :=
      c.iSup_basicOpen_inf_eq.symm
    _ ≤ ⨆ (e : ℕ) (x : 𝒜 (e + c.degree)) (y : 𝒜 e),
        AlgebraicGeometry.Proj.basicOpen 𝒜 ((x : A) * (y : A)) := by
      refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
      let f' : 𝒜 (0 + c.degree) := ⟨f, by simpa using c.sections_mem f hf⟩
      let g : 𝒜 0 := ⟨1, SetLike.one_mem_graded 𝒜⟩
      calc
        AlgebraicGeometry.Proj.basicOpen 𝒜 f ⊓ Y
            ≤ AlgebraicGeometry.Proj.basicOpen 𝒜 f := inf_le_left
        _ = AlgebraicGeometry.Proj.basicOpen 𝒜 ((f' : A) * (g : A)) := by simp [f', g]
        _ ≤ ⨆ (e : ℕ) (x : 𝒜 (e + c.degree)) (y : 𝒜 e),
            AlgebraicGeometry.Proj.basicOpen 𝒜 ((x : A) * (y : A)) :=
          le_iSup_of_le 0 <| le_iSup_of_le f' <| le_iSup_of_le g le_rfl

/-- On an open covered by standard opens of homogeneous elements of one degree `d`, the twists
`𝒪(dn)` are invertible ([Stacks, Tag 01MW (2)]). -/
@[stacks 01MW "(2), on an open covered by standard opens of one degree", ega "II 2.5.8"]
theorem isInvertible_restrict_twistingSheaf_mul_degree
    (Y : (AlgebraicGeometry.Proj 𝒜).Opens)
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒜 Y) (n : ℤ) :
    SheafOfModules.IsInvertible Y.toScheme.presheaf Y.toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback Y.ι).obj
        (twistingSheaf 𝒜 ((C.degree : ℤ) * n))) :=
  ((GoodOpenClose.isGoodOpen_iff_le_whereInvertible 𝒜 C.degree Y).mpr
    (le_whereInvertible 𝒜 Y C)).1 n

end DCAG.AlgebraicGeometry.CommonDegreeTwist

end
