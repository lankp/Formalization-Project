/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeProjectionFormulaPointwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.KunnethIsomorphism

/-!
# The base-change coherence transported at one object

`library/Preliminaries/Categories/Adjunction/BaseChangeProjectionFormula.lean` identifies `Rg`
applied
to the base change map of a square of adjunctions with a projection-formula map, and transports
that identification along two isomorphisms

`ι : Lg ⋙ Rg ≅ A(-, H)` and `ι' : Lg' ⋙ Rg' ≅ B(-, Lf H)`

of the two endofunctors with tensor products.  In the intended geometric situation those two
isomorphisms are [Stacks, Tag 08I9], and they are **not** available as isomorphisms of functors:
[Stacks, Tag 08I9] holds at a complex with quasi-coherent cohomology and not at an arbitrary one,
because the projection formula it is built from — [Stacks, Tag 08EU] — needs quasi-coherence.

This module therefore redoes the transport **one object at a time**.  Every object at which an
identification is needed is named in the hypotheses, so a consumer supplies [Stacks, Tag 08I9]
exactly where it holds.  Three objects occur, and in the geometric situation all three have
quasi-coherent cohomology whenever `K` does: `Rf K`, `Lf (Rf K)` and `K` itself.

## Main results

* `DCAG.CategoryTheory.BaseChange.mateEquiv_app_eq_of_map_comp_counit`: a mate is pinned at one
  object by the image of that object's component under `Lf(-) ≫ ε`.
* `DCAG.CategoryTheory.BaseChange.map_adjunctionTensorMapRight_comp_counit`,
  `…mateEquiv_app_eq_adjunctionTensorMapRight_of_app`,
  `…isIso_mateEquiv_app_of_isIso_adjunctionTensorMapRight` and
  `…isIso_pushforward_map_of_isIso_adjunctionTensorMapRight_app`: the same four statements with
  the fixed tensor factor on the **left**, which is the order [Stacks, Tag 08I9] produces.  In
  that order the three identifications are [Stacks, Tag 08I9] itself, with no braiding; the
  braiding enters once, to get the interchanged-order projection formula out of
  [Stacks, Tag 08EU].

## Implementation notes

The pinning lemma is the only thing that replaces the global argument.  A mate is determined by
its transpose, so its component at `K` is determined by `Lf(-) ≫ ε` of that component; the
hypothesis of `mateEquiv_app_eq_of_map_comp_counit` is exactly the value
`CategoryTheory.mateEquiv_counit` computes, and `CategoryTheory.adjunctionTensorMap` has the
matching equation `CategoryTheory.map_adjunctionTensorMap_comp_counit`.  Comparing the two is
then one naturality of the counit and one hypothesis.

The hypothesis `hcompat` here is the component at `Rf K` of the equality of 2-squares that
`DCAG.CategoryTheory.BaseChange.pushforward_map_eq_adjunctionTensorMap` asks for globally, and
`hcounit` is the naturality square of the second identification at the single morphism
`ε_K : Lf (Rf K) ⟶ K`.  Neither is weaker than the global datum restricted to these objects;
they are literally its components, so a consumer with the global datum can discharge them by
`congrArg`, and a consumer with only the quasi-coherent case — which is the geometric one — can
discharge them where it holds.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.TwoSquare
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### A mate is pinned at one object -/

section Pointwise

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  {Lf : A ⥤ B} {Rf : B ⥤ A} {M : A ⥤ A} {M' : B ⥤ B}

/-- **A mate is pinned at one object by its transpose there.**  For a 2-square
`w : M ⋙ Lf ⟶ Lf ⋙ M'` and an adjunction `Lf ⊣ Rf`, a morphism
`u : M (Rf K) ⟶ Rf (M' K)` whose image under `Lf(-) ≫ ε` is the value
`CategoryTheory.mateEquiv_counit` computes is the component of the mate at `K`.

This is what replaces the global transport: `CategoryTheory.mateEquiv` is a bijection, so the
component of a mate at one object is determined by its transpose at that object, and nothing
about the square at other objects enters. -/
theorem mateEquiv_app_eq_of_map_comp_counit (adjf : Lf ⊣ Rf) (w : TwoSquare M Lf Lf M') (K : B)
    (u : M.obj (Rf.obj K) ⟶ Rf.obj (M'.obj K))
    (hu : Lf.map u ≫ adjf.counit.app (M'.obj K) =
      w.app (Rf.obj K) ≫ M'.map (adjf.counit.app K)) :
    (mateEquiv adjf adjf w).app K = u := by
  have hinj : ∀ a b : M.obj (Rf.obj K) ⟶ Rf.obj (M'.obj K),
      Lf.map a ≫ adjf.counit.app (M'.obj K) =
        Lf.map b ≫ adjf.counit.app (M'.obj K) → a = b := by
    intro a b h
    refine (adjf.homEquiv _ _).symm.injective ?_
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact h
  exact hinj _ _ ((mateEquiv_counit adjf adjf w K).trans hu.symm)

/-- The mate at `K` is a conjugate of `a` when `a` and the identifications are compatible with
`w` and the counit. -/
private theorem mateEquiv_app_eq_comp_of_counit (adjf : Lf ⊣ Rf) (w : TwoSquare M Lf Lf M') (K : B)
    {Y₂ Y₃ : B} {X' : A} (ι₁ : M.obj (Rf.obj K) ≅ X') (ι₂ : M'.obj (Lf.obj (Rf.obj K)) ≅ Y₂)
    (ι₃ : M'.obj K ≅ Y₃) (β : Lf.obj X' ⟶ Y₂) (c : Y₂ ⟶ Y₃) (a : X' ⟶ Rf.obj Y₃)
    (ha : Lf.map a ≫ adjf.counit.app Y₃ = β ≫ c)
    (hcompat : w.app (Rf.obj K) = Lf.map ι₁.hom ≫ β ≫ ι₂.inv)
    (hcounit : M'.map (adjf.counit.app K) ≫ ι₃.hom = ι₂.hom ≫ c) :
    (mateEquiv adjf adjf w).app K = ι₁.hom ≫ a ≫ Rf.map ι₃.inv := by
  refine mateEquiv_app_eq_of_map_comp_counit adjf w K _ ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    adjf.counit_naturality ι₃.inv, reassoc_of% ha, hcompat, Category.assoc, Category.assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, hcounit, ι₂.inv_hom_id_assoc]

variable (adjf : Lf ⊣ Rf) (w : TwoSquare M Lf Lf M')
  (TA : A × A ⥤ A) (TB : B × B ⥤ B) (α : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (H : A)

/-- **The defining equation of the interchanged-order projection-formula map, transposed.**  The
analogue of `CategoryTheory.map_adjunctionTensorMap_comp_counit` for
`DCAG.Cohomology.DerivedKunneth.adjunctionTensorMapRight`, whose counit is taken in the second
tensor factor. -/
@[reassoc]
theorem map_adjunctionTensorMapRight_comp_counit (G : B) :
    Lf.map (DCAG.Cohomology.DerivedKunneth.adjunctionTensorMapRight adjf TA TB α H G) ≫
        adjf.counit.app (TB.obj (Lf.obj H, G)) =
      α.app (H, Rf.obj G) ≫ TB.map (𝟙 (Lf.obj H) ×ₘ adjf.counit.app G) := by
  have h := (adjf.homEquiv (TA.obj (H, Rf.obj G)) (TB.obj (Lf.obj H, G))).symm_apply_apply
    (α.app (H, Rf.obj G) ≫ TB.map (𝟙 (Lf.obj H) ×ₘ adjf.counit.app G))
  rw [Adjunction.homEquiv_counit] at h
  exact h

/-- **The coherence transported at one object, with the fixed tensor factor on the left.**  The
variant of `DCAG.CategoryTheory.BaseChange.mateEquiv_app_eq_adjunctionTensorMap_of_app` in
which the two endofunctors are identified with `TA(H, -)` and `TB(Lf H, -)` rather than with
`TA(-, H)` and `TB(-, Lf H)`.

This is the order [Stacks, Tag 08I9] produces — it identifies `Rg_*Lg^*E` with
`g_*𝒪_{S'} ⊗^𝐋 E`, the fixed factor on the left — so the geometric application needs no
braiding to build the three identifications.  The braiding enters once, and only to get
invertibility of the interchanged-order projection-formula map out of [Stacks, Tag 08EU], which
is `DCAG.Cohomology.DerivedKunneth.isIso_adjunctionTensorMapRight_of_braiding`. -/
theorem mateEquiv_app_eq_adjunctionTensorMapRight_of_app (K : B)
    (ι₁ : M.obj (Rf.obj K) ≅ TA.obj (H, Rf.obj K))
    (ι₂ : M'.obj (Lf.obj (Rf.obj K)) ≅ TB.obj (Lf.obj H, Lf.obj (Rf.obj K)))
    (ι₃ : M'.obj K ≅ TB.obj (Lf.obj H, K))
    (hcompat : w.app (Rf.obj K) =
      Lf.map ι₁.hom ≫ α.app (H, Rf.obj K) ≫ ι₂.inv)
    (hcounit : M'.map (adjf.counit.app K) ≫ ι₃.hom =
      ι₂.hom ≫ TB.map (𝟙 (Lf.obj H) ×ₘ adjf.counit.app K)) :
    (mateEquiv adjf adjf w).app K =
      ι₁.hom ≫ DCAG.Cohomology.DerivedKunneth.adjunctionTensorMapRight adjf TA TB α H K ≫
        Rf.map ι₃.inv := by
  exact mateEquiv_app_eq_comp_of_counit adjf w K ι₁ ι₂ ι₃ _ _ _
    (map_adjunctionTensorMapRight_comp_counit adjf TA TB α H K) hcompat hcounit

end Pointwise

end DCAG.CategoryTheory.BaseChange

end
