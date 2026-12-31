/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/BaseChangeCommutation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange

/-!
# Base change of objects over a cartesian square

## Main definitions

* `CategoryTheory.overPullbackBaseChangeIso`: for a cartesian square with sides `f : T ⟶ S`, `g : S'
  ⟶ S`, `f' : T' ⟶ S'` and `g' : T' ⟶ T`, an object over `S'` has the same base change along `f`, as
  an object over `S`, and along `f'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

/-- The base change of an object over `S'` along `f'`, as a base change along `f`. -/
theorem isPullback_fst_snd_comp {C : Type*} [Category C] [HasPullbacks C]
    {T' T S' S : C} {g' : T' ⟶ T} {f' : T' ⟶ S'} {f : T ⟶ S} {g : S' ⟶ S}
    (h : IsPullback g' f' f g) (X : Over S') :
    IsPullback (pullback.fst X.hom f') (pullback.snd X.hom f' ≫ g') (X.hom ≫ g) f :=
  (IsPullback.of_hasPullback X.hom f').paste_vert h.flip

/-- For a cartesian square with sides `f`, `g`, `f'` and `g'`, composition with `g` followed by base
change along `f` is base change along `f'` followed by composition with `g'`. -/
noncomputable def overPullbackBaseChangeIso
    {C : Type*} [Category C] [HasPullbacks C]
    {T' T S' S : C} (g' : T' ⟶ T) (f' : T' ⟶ S') (f : T ⟶ S) (g : S' ⟶ S)
    (h : IsPullback g' f' f g) :
    Over.map g ⋙ Over.pullback f ≅ Over.pullback f' ⋙ Over.map g' :=
  NatIso.ofComponents
    (fun X ↦ Over.isoMk
      (IsPullback.isoIsPullback _ _ (IsPullback.of_hasPullback (X.hom ≫ g) f)
        (isPullback_fst_snd_comp h X))
      (IsPullback.isoIsPullback_hom_snd _ _ _ (isPullback_fst_snd_comp h X)))
    fun {X Y} k ↦ by
      have hX := isPullback_fst_snd_comp h X
      have hY := isPullback_fst_snd_comp h Y
      have hLX := IsPullback.of_hasPullback (X.hom ≫ g) f
      have hLY := IsPullback.of_hasPullback (Y.hom ≫ g) f
      ext
      change pullback.lift (pullback.fst (X.hom ≫ g) f ≫ k.left) (pullback.snd (X.hom ≫ g) f) _ ≫
          (IsPullback.isoIsPullback _ _ hLY hY).hom =
        (IsPullback.isoIsPullback _ _ hLX hX).hom ≫
          pullback.lift (pullback.fst X.hom f' ≫ k.left) (pullback.snd X.hom f') _
      apply hY.hom_ext
      · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_fst _ _ hLY hY,
          pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
          IsPullback.isoIsPullback_hom_fst _ _ hLX hX]
      · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_snd _ _ hLY hY,
          pullback.lift_snd, pullback.lift_snd_assoc, IsPullback.isoIsPullback_hom_snd _ _ hLX hX]

end CategoryTheory
