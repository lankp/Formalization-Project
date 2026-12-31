/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/LocalLiftingOverASlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Preliminaries.ModulesOnSites.OverFunctorFree
import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local lifting of morphisms from a direct summand of a finite free module, over a slice

Let `R` be a sheaf of rings on a site and let `Y` be an object of the site. A morphism of modules
over `R|_Y` whose source is a direct summand of a finite free module lifts through an epimorphism
along the arrows of a covering sieve of `Y`.

## Main results

* `DCAG.StrictlyPerfect.LocalLiftingOverSlice.iInf_mem`: a finite intersection of covering sieves
  is covering.
* `DCAG.StrictlyPerfect.LocalLiftingOverSlice.exists_local_lift`: the lift.

## References

* [Stacks Project, Tag 08C6](https://stacks.math.columbia.edu/tag/08C6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.StrictlyPerfect.LocalLiftingOverSlice

universe v₁ u₁ u

section Sieves

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)

/-- A finite intersection of covering sieves is covering. -/
@[sga "4 II 1.1.1"]
lemma iInf_mem {X : C} {I : Type*} [Finite I] (S : I → Sieve X) (hS : ∀ i, S i ∈ J X) :
    (⨅ i, S i) ∈ J X := by
  classical
  cases nonempty_fintype I
  have key (t : Finset I) : t.inf S ∈ J X := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t _ ih =>
      rw [Finset.inf_insert]
      exact J.intersection_covering (hS i) ih
  rw [show (⨅ i, S i) = (Finset.univ : Finset I).inf S by simp [Finset.inf_eq_iInf]]
  exact key _

/-- If the sieve of `Y` which corresponds to a sieve `S` of the slice over `Y` contains `g`, then
`S` contains the arrow of the slice given by `g`. -/
lemma mem_of_mem_overEquiv {Y V : C} (S : Sieve (Over.mk (𝟙 Y))) {g : V ⟶ Y}
    (hg : Sieve.overEquiv (Over.mk (𝟙 Y)) S g) :
    S (Over.homMk g (by simp) : Over.mk g ⟶ Over.mk (𝟙 Y)) := by
  have heq : (Over.homMk (𝟙 V) (by simp) : Over.mk g ⟶ Over.mk (g ≫ (Over.mk (𝟙 Y)).hom)) ≫
      (Over.homMk g : Over.mk (g ≫ (Over.mk (𝟙 Y)).hom) ⟶ Over.mk (𝟙 Y)) =
        Over.homMk g (by simp) := by
    ext
    simp
  rw [← heq]
  exact S.downward_closed ((Sieve.overEquiv_iff S g).mp hg) _

end Sieves

section Lift

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [HasPullbacks C] {R : Sheaf J RingCat.{u}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

open _root_.SheafOfModules

/-- A section of `P` over `g : V ⟶ Y` as a global section of the restriction of `P` along `g`. -/
noncomputable def overMapSectionOfOver {Y : C} (P : SheafOfModules.{u} (R.over Y)) {V : C}
    (g : V ⟶ Y) (x : P.val.obj (op (Over.mk g))) : ((overMap.{u} R g).obj P).sections where
  val W := P.val.map (Over.homMk W.unop.hom : (Over.map g).obj W.unop ⟶ Over.mk g).op x
  property := by
    intro W Z h
    have harr : (Over.map g).map h.unop ≫
        (Over.homMk W.unop.hom : (Over.map g).obj W.unop ⟶ Over.mk g) =
          (Over.homMk Z.unop.hom : (Over.map g).obj Z.unop ⟶ Over.mk g) := by
      ext
      simp
    change P.val.map ((Over.map g).map h.unop).op
      (P.val.map (Over.homMk W.unop.hom : (Over.map g).obj W.unop ⟶ Over.mk g).op x) = _
    rw [← P.val.map_comp_apply, ← op_comp, harr]

/-- Sections of `P` over `g : V ⟶ Y` which `p` takes to the restrictions of the generators of
`q : R^{(I)} ⟶ N` define a lift of the restriction of `q` along `g`. -/
private theorem freeHomEquiv_symm_comp_map {Y V : C} (g : V ⟶ Y)
    {N P : SheafOfModules.{u} (R.over Y)} (p : P ⟶ N) {I : Type u} (q : free I ⟶ N)
    (t : I → P.val.obj (op (Over.mk g)))
    (ht : ∀ i, p.val.app (op (Over.mk g)) (t i) = (N.freeHomEquiv q i).val (op (Over.mk g))) :
    ((overMap.{u} R g).obj P).freeHomEquiv.symm (fun i ↦ overMapSectionOfOver P g (t i)) ≫
        (overMap.{u} R g).map p =
      (overMapFreeIso R g I).hom ≫ (overMap.{u} R g).map q := by
  apply ((overMap.{u} R g).obj N).freeHomEquiv.injective
  funext i
  rw [freeHomEquiv_comp_apply, Equiv.apply_symm_apply]
  change sectionsMap ((overMap.{u} R g).map p) (overMapSectionOfOver P g (t i)) =
    ((overMap.{u} R g).obj N).unitHomEquiv
      (ιFree i ≫ (overMapFreeIso R g I).hom ≫ (overMap.{u} R g).map q)
  rw [ιFree_overMapFreeIso_hom'_assoc R g I i ((overMap.{u} R g).map q)]
  apply PresheafOfModules.sections_ext
  intro W
  change p.val.app (op ((Over.map g).obj W.unop))
      (P.val.map (Over.homMk W.unop.hom : (Over.map g).obj W.unop ⟶ Over.mk g).op (t i)) =
    (N.freeHomEquiv q i).val (op ((Over.map g).obj W.unop))
  rw [PresheafOfModules.naturality_apply, ht i]
  exact (N.freeHomEquiv q i).property
    (Over.homMk W.unop.hom : (Over.map g).obj W.unop ⟶ Over.mk g).op

/-- Let `M` be a direct summand of a free `R|_Y`-module of finite rank and let `p : P ⟶ N` be an
epimorphism. Then a morphism `f : M ⟶ N` lifts through `p` after restriction along the arrows of a
covering sieve of `Y`. -/
theorem exists_local_lift {Y : C} {M N P : SheafOfModules.{u} (R.over Y)} (f : M ⟶ N)
    (p : P ⟶ N) [Epi p] {I : Type u} [Finite I] (ρ : Retract M (free I)) :
    ∃ S : Sieve Y, S ∈ J Y ∧ ∀ ⦃V : C⦄ (g : V ⟶ Y), S g →
      ∃ l : (overMap.{u} R g).obj M ⟶ (overMap.{u} R g).obj P,
        l ≫ (overMap.{u} R g).map p = (overMap.{u} R g).map f := by
  let TY : Over Y := Over.mk (𝟙 Y)
  let s : I → N.sections := N.freeHomEquiv (ρ.r ≫ f)
  choose S hS hSlift using fun i : I ↦
    DCAG.SheafOfModules.EpiMono.exists_covering_of_epi p ((s i).val (op TY))
  refine ⟨⨅ i, Sieve.overEquiv TY (S i), iInf_mem J _ hS, fun V g hg ↦ ?_⟩
  let θ : Over.mk g ⟶ TY := Over.homMk g (by simp [TY])
  choose t ht using fun i ↦ hSlift i θ
    (mem_of_mem_overEquiv (S i) (iInf_le (fun i ↦ Sieve.overEquiv TY (S i)) i g hg))
  have hk := freeHomEquiv_symm_comp_map g p (ρ.r ≫ f) t
    fun i ↦ (ht i).trans ((s i).property θ.op)
  refine ⟨(overMap.{u} R g).map ρ.i ≫ (overMapFreeIso R g I).inv ≫
    ((overMap.{u} R g).obj P).freeHomEquiv.symm fun i ↦ overMapSectionOfOver P g (t i), ?_⟩
  rw [Category.assoc, Category.assoc, hk, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    ρ.retract_assoc]

end Lift

end DCAG.StrictlyPerfect.LocalLiftingOverSlice

end
