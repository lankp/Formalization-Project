/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/CompositeCollapseComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.CompositeCollapse

/-!
# Two isomorphisms for the derived functors of a composite

Let `A` be acyclic for a left exact functor `G`, and let `T` be left exact. If `G` takes injective
objects to injective objects, `DCAG.RightDerivedComp.objIso` is an isomorphism of `Rⁿ(G ⋙ T)(A)`
with `Rⁿ T(G A)`. If `G` takes them to `T`-acyclic objects,
`DCAG.RightDerivedComp.objIsoOfAcyclicImage` is one. Under the first hypothesis the two are equal.

## Main results

* `DCAG.RightDerivedComp.objIso_eq_objIsoOfAcyclicImage`: the two isomorphisms are equal.
-/

@[expose] public section

open CategoryTheory Limits

namespace DCAG.RightDerivedComp

/-- Let `G` take injective objects to injective objects, and let `A` be `G`-acyclic. The two
isomorphisms of `Rⁿ(G ⋙ T)(A)` with `Rⁿ T(G A)`, by the injectivity and by the `T`-acyclicity of the
image of an injective resolution, are equal. -/
theorem objIso_eq_objIsoOfAcyclicImage {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
    [EnoughInjectives D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [G.PreservesInjectiveObjects]
    (T : D ⥤ E) [T.Additive] [PreservesFiniteLimits T] {A : C}
    (hA : ∀ n, 0 < n → IsZero ((G.rightDerived n).obj A))
    (hGT : ∀ Z : C, Injective Z → acyclic T (G.obj Z)) (n : ℕ) :
    objIso G (injectiveResolution A) hA T n = objIsoOfAcyclicImage G T hA hGT n := by
  have : QuasiIso (mapι G (injectiveResolution A)) :=
    quasiIso_mapι G (injectiveResolution A) hA
  refine Iso.ext ?_
  rw [objIso_hom_eq G (injectiveResolution A) hA T n (injectiveResolution (G.obj A))
    (descOfResolution (mapι G (injectiveResolution A)) (injectiveResolution (G.obj A))) ?_]
  · rfl
  · have h := comp_descOfResolution (D := D) (mapι G (injectiveResolution A))
      (injectiveResolution (G.obj A))
    have h0 := HomologicalComplex.congr_hom h 0
    rw [HomologicalComplex.comp_f, mapι_f_zero] at h0
    exact h0

end DCAG.RightDerivedComp
