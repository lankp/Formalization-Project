/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/DenominatorRule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Meromorphic.Denominators

/-!
# The denominator rule

## Main results

* `CategoryTheory.Limits.exists_map_pullback_fst_eq_iff`: which elements lift to a fibre product,
  for a functor to a concrete category that preserves it.
* `AlgebraicGeometry.exists_denominatorIdeal_inclusion_app_eq_iff`: a function `f` over `V` lies in
  the ideal of denominators of a meromorphic section `s` of `L` if and only if `f s` is a section
  of `L` over `V`.

## References

* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
* [Stacks Project, Tag 02P1](https://stacks.math.columbia.edu/tag/02P1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.ConcreteCategory

universe v u

namespace CategoryTheory.Limits

/-- Let `G` be a functor into a concrete category which preserves the pullback of `g` and `h`.
An element of `G.obj A` is the image of an element of `G.obj (pullback g h)` under the first
projection exactly when it agrees, after `G.map g`, with the image of some element of `G.obj B`
under `G.map h`. -/
theorem exists_map_pullback_fst_eq_iff {C : Type*} [Category C] {D : Type*} [Category.{v} D]
    {FD : D → D → Type*} {DD : D → Type v} [∀ X Y, FunLike (FD X Y) (DD X) (DD Y)]
    [ConcreteCategory.{v} D FD]
    (G : C ⥤ D) {A B S : C} (g : A ⟶ S) (h : B ⟶ S)
    [HasPullback g h] [PreservesLimit (cospan g h) G]
    [HasPullback (G.map g) (G.map h)]
    [PreservesLimit (cospan (G.map g) (G.map h)) (forget D)]
    (a : ToType (G.obj A)) :
    (∃ d : ToType (G.obj (pullback g h)), G.map (pullback.fst g h) d = a) ↔
      ∃ b : ToType (G.obj B), G.map g a = G.map h b := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨G.map (pullback.snd g h) d, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.map_comp,
      ← G.map_comp, pullback.condition]
  · rintro ⟨b, hab⟩
    refine ⟨(PreservesPullback.iso G g h).inv (Concrete.pullbackMk _ _ a b hab), ?_⟩
    rw [← ConcreteCategory.comp_apply, PreservesPullback.iso_inv_fst,
      Concrete.pullbackMk_fst]

end CategoryTheory.Limits

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- A section `f` of `𝒪_X` over `V` lies in the ideal of denominators of a meromorphic section `s`
of `L` if and only if `f s` is a section of `L` over `V` ([Stacks, Tag 02P0]). -/
@[stacks 02P0 "the denominator rule"]
theorem exists_denominatorIdeal_inclusion_app_eq_iff
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L) (V : Opens X)
    (f : (SheafOfModules.unit
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf)).val.obj
        (op V)) :
    (∃ d : (denominatorIdeal X L s).val.obj (op V),
      (denominatorIdealι X L s).val.app (op V) d = f) ↔
    (∃ t : L.val.obj (op V),
      (meromorphicSectionMul X L s).val.app (op V) f =
        (toMeromorphicSectionSheafAsModule X L).val.app (op V) t) :=
  exists_map_pullback_fst_eq_iff
    (SheafOfModules.evaluation
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf) (op V))
    (meromorphicSectionMul X L s) (toMeromorphicSectionSheafAsModule X L) f

end AlgebraicGeometry
