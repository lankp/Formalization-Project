/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingDoubleEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingIsomorphism

/-!
# The currying isomorphism on local sections

Let `(C, O)` be a ringed site and `K`, `L`, `M` complexes of `O`-modules. The isomorphism
`SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗ L), M)` takes a local section `α` to the section
with `k ⊗ l ↦ α(k)(l)`.

## Main results

* `AlgebraicGeometry.RingedSite.applyHomSectionOver_curryFun_tensorComplexSection`: this formula.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
-/

@[expose] public section

open CategoryTheory Opposite DCAG.SheafOfModules.Tensor

noncomputable section

namespace AlgebraicGeometry.RingedSite

universe u

variable (X : RingedSite.{u, u, u}) [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The curried section of `α` takes `k ⊗ l` to `α(k)(l)`. -/
theorem applyHomSectionOver_curryFun_tensorComplexSection
    {K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    {n : ℤ} (U : X.C)
    (α : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U))
    (t r c d q : ℤ) (htr : t + r = c) (hcd : c + n = d) (htq : t + n = q)
    (hrd : r + q = d) (k : (K.X t).val.obj (op U)) (l : (L.X r).val.obj (op U)) :
    applyHomSectionOver X
        (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M) U U
        (𝟙 U) n c d hcd (curryFun X U α) (tensorComplexSection X t r c htr k l) =
      applyHomSection X (sheafHomComplex X L M) U q r d hrd
        (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U U (𝟙 U) n t q
          htq α k) l := by
  rw [applyHomSectionOver_curryFun X U α c d hcd t r htr (𝟙 U) k l,
    ← curryRule_degree X U α t r d q htq hrd (𝟙 U) k l]

end AlgebraicGeometry.RingedSite

end
