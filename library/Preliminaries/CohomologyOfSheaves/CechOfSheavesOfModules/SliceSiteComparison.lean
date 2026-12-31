/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/SliceSiteComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplex
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing

/-!
# The Čech complex over a slice site is the explicit Čech complex of the cover

Let `X` be a topological space carrying a sheaf of rings `R`, let `V` be an open subset, let
`U : ι → Opens X` be a cover of `V` and let `I` be a sheaf of `R`-modules. There are two
Čech complexes in play.

* The **slice model** `DCAG.Cohomology.CechSheaf.cechComplex V U hU I` is
  `CategoryTheory.cechComplexFunctor` of the family `coverObject U hU` of objects of the slice
  category `Over V`, applied to the presheaf of `R(V)`-modules of sections on `Over V`. It is a
  complex of `R(V)`-modules.
* The **explicit model** `DCAG.Cech.cechComplex U ℱ` has for its degree-`p` term the group of
  families `s_{i_0 … i_p} ∈ ℱ(U_{i_0} ∩ … ∩ U_{i_p})` and the alternating sum of the face
  restrictions for its differential. All of the alternating and ordered theory — Tags 01FH,
  01FJ, 01FM — and its comparison with `CategoryTheory.cechComplexFunctor` on the site
  `Opens X` are stated for that model.

This file identifies the two, as cochain complexes of abelian groups: the comparison sends a
cochain of the slice model to the family of its components, which is a bijection in each degree
and commutes with the two differentials.

## Main definitions

* `toCochainFun` and `toCochain`: taking the family of components of a cochain of the slice
  model, as a function and as a morphism of abelian groups.

## Main results

* `toCochainFun_injective` and `toCochainFun_surjective`: a cochain of the slice model is
  exactly a family of sections over the intersections.
* `toCochainFun_md`: taking components turns the slice differential into the explicit Čech
  differential of Tag 01FJ.

## References

* [Stacks Project, Tag 01FG](https://stacks.math.columbia.edu/tag/01FG)
* [Stacks Project, Tag 01FH](https://stacks.math.columbia.edu/tag/01FH)
* [Stacks Project, Tag 01FJ](https://stacks.math.columbia.edu/tag/01FJ)
* [Stacks Project, Tag 01FM](https://stacks.math.columbia.edu/tag/01FM)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.Basis (res res_id res_res res_zero res_sum res_zsmul)

universe uX uR uM

attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] AddCommGrpCat.hasLimitsOfSize
attribute [local implicit_reducible] CechCochains.Cochain
attribute [local implicit_reducible] DCAG.Cohomology.CechSheaf.cechComplex

namespace DCAG.Cohomology.CechSheaf

noncomputable section

variable {Y : Type uX} [TopologicalSpace Y]

/-- Restricting a section along an equality of opens and back changes nothing. -/
theorem res_ge_res_le (Q : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{uM}) {W W' : Opens Y} (h : W = W')
    (s : ToType (Q.obj (op W'))) : res Q h.ge (res Q h.le s) = s :=
  (res_res Q h.ge h.le s).trans (res_id _ _)

/-- Restricting a section along an equality of opens and back changes nothing. -/
theorem res_le_res_ge (Q : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{uM}) {W W' : Opens Y} (h : W = W')
    (s : ToType (Q.obj (op W))) : res Q h.le (res Q h.ge s) = s :=
  (res_res Q h.le h.ge s).trans (res_id _ _)

variable {X : Type uX} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{uR}}
  {ι : Type uM}
  (V : Opens X) (U : ι → Opens X) (hU : V = ⨆ i, U i) (I : SheafOfModules.{uM} R)

/-! ### The slice model, read in abelian groups -/

/-- Taking components of a cochain of the module-valued Čech complex is additive. -/
theorem mcomp_add {n : ℕ}
    (s t : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X n))
    (x : Fin (n + 1) → ι) :
    mcomp V U hU I (s + t) x = mcomp V U hU I s x + mcomp V U hU I t x :=
  (congrArg (res (abSections I) (inter_coverObject_left V U hU x).ge)
      (map_add (ConcreteCategory.hom
        (π (coverObject U hU) (sectionsPresheaf V I) n x)) s t)).trans
    (map_add _ _ _)

/-! ### Taking components -/

/-- The family of components of a cochain of the module-valued Čech complex, read as a Čech
cochain of the explicit model of Tag 01FJ: the component at a tuple is a section of `I` over
the intersection of the members of the cover selected by that tuple. -/
def toCochainFun {n : ℕ}
    (s : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X n)) :
    CechCochains.Cochain (X := TopCat.of X) U (abSections I) n :=
  fun x ↦ res (abSections I) (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x).ge
    (mcomp V U hU I s x)

/-- The value of `toCochainFun` at a tuple is the component of the cochain there. -/
theorem toCochainFun_apply {n : ℕ}
    (s : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X n))
    (x : Fin (n + 1) → ι) :
    toCochainFun V U hU I s x =
      res (abSections I) (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x).ge
        (mcomp V U hU I s x) :=
  rfl

/-- **A cochain of the slice model is determined by its components.** -/
theorem toCochainFun_injective {n : ℕ} :
    Function.Injective (toCochainFun V U hU I (n := n)) := by
  intro s t h
  refine mcech_ext V U hU I s t fun x ↦ ?_
  have h2 := congrArg
    (res (abSections I) (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x).le)
    (congrFun h x)
  rwa [toCochainFun_apply, toCochainFun_apply,
    res_le_res_ge (abSections I) (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x),
    res_le_res_ge (abSections I) (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x)] at h2

/-- **Every family of sections over the intersections is the family of components of a cochain
of the slice model.** -/
theorem toCochainFun_surjective {n : ℕ} :
    Function.Surjective (toCochainFun V U hU I (n := n)) := fun f ↦
  ⟨mmk V U hU I fun x ↦
      res (abSections I) (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x).le (f x),
    funext fun x ↦
      (congrArg (res (abSections I) (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x).ge)
          (mcomp_mmk V U hU I _ x)).trans
        (res_ge_res_le (abSections I)
          (DCAG.Cech.cechComplexInter_eq (X := TopCat.of X) U x) (f x))⟩

/-! ### The two differentials -/

/-- **Taking components turns the slice differential into the explicit Čech differential.**
Both are the alternating sum, over the omitted index, of the restrictions of the components. -/
theorem toCochainFun_md {n : ℕ}
    (s : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X n))
    (y : Fin (n + 2) → ι) :
    toCochainFun V U hU I (md V U hU I s) y =
      CechCochains.cechD (X := TopCat.of X) U (abSections I) n (toCochainFun V U hU I s) y := by
  have hR : CechCochains.cechD (X := TopCat.of X) U (abSections I) n (toCochainFun V U hU I s) y =
      ∑ a : Fin (n + 2), (-1 : ℤ) ^ (a : ℕ) •
        res (abSections I) (CechCochains.inter_le_omit (X := TopCat.of X) U y a)
          (toCochainFun V U hU I s (y ∘ a.succAbove)) := rfl
  rw [hR, toCochainFun_apply,
    show mcomp V U hU I (md V U hU I s) y = _ from mcomp_md V U hU I s y, res_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [res_zsmul, res_res, toCochainFun_apply, res_res]

end

end DCAG.Cohomology.CechSheaf

end
