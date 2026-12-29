/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/BaseChangeCommutation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange

/-!
# Base change for direct images on the big and small étale sites

Let `B` be a big étale site and let

```
T' --g'--> T
|          |
f'         f
v          v
S' --g---> S
```

be a cartesian square in it. Direct image along `f` then commutes with inverse image along
`g`, both when the inverse image lands in the small étale topos of `S'` and when it lands in
the big étale topos over `S'`.

## Main definitions

* `CategoryTheory.overPullbackBaseChangeIso` — for a cartesian square in any category with
  fibre products, composition along `g` followed by base change along `f` is base change along
  `f'` followed by composition along `g'`.

## References

* [Stacks Project, Tag 0DDA](https://stacks.math.columbia.edu/tag/0DDA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

/-- For a cartesian square with vertical maps `f`, `f'` and horizontal maps `g`, `g'`,
composition along `g` followed by base change along `f` agrees with base change along `f'`
followed by composition along `g'`. -/
public noncomputable def overPullbackBaseChangeIso
    {C : Type*} [Category C] [HasPullbacks C]
    {T' T S' S : C} (g' : T' ⟶ T) (f' : T' ⟶ S') (f : T ⟶ S) (g : S' ⟶ S)
    (h : IsPullback g' f' f g) :
    Over.map g ⋙ Over.pullback f ≅ Over.pullback f' ⋙ Over.map g' := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · let hX : IsPullback
        (pullback.fst X.hom f')
        (pullback.snd X.hom f' ≫ g')
        (X.hom ≫ g) f :=
      (IsPullback.of_hasPullback X.hom f').paste_vert h.flip
    let hL : IsPullback (pullback.fst (X.hom ≫ g) f)
        (pullback.snd (X.hom ≫ g) f) (X.hom ≫ g) f :=
      IsPullback.of_hasPullback _ _
    exact Over.isoMk (IsPullback.isoIsPullback _ _ hL hX) (by
      change (IsPullback.isoIsPullback _ _ hL hX).hom ≫
          (pullback.snd X.hom f' ≫ g') = pullback.snd (X.hom ≫ g) f
      simpa only [Category.assoc] using IsPullback.isoIsPullback_hom_snd _ _ hL hX)
  · intro X Y k
    apply Over.OverMorphism.ext
    let hX : IsPullback
        (pullback.fst X.hom f')
        (pullback.snd X.hom f' ≫ g')
        (X.hom ≫ g) f :=
      (IsPullback.of_hasPullback X.hom f').paste_vert h.flip
    let hY : IsPullback
        (pullback.fst Y.hom f')
        (pullback.snd Y.hom f' ≫ g')
        (Y.hom ≫ g) f :=
      (IsPullback.of_hasPullback Y.hom f').paste_vert h.flip
    let hLX : IsPullback (pullback.fst (X.hom ≫ g) f)
        (pullback.snd (X.hom ≫ g) f) (X.hom ≫ g) f :=
      IsPullback.of_hasPullback _ _
    let hLY : IsPullback (pullback.fst (Y.hom ≫ g) f)
        (pullback.snd (Y.hom ≫ g) f) (Y.hom ≫ g) f :=
      IsPullback.of_hasPullback _ _
    let eX := IsPullback.isoIsPullback _ _ hLX hX
    let eY := IsPullback.isoIsPullback _ _ hLY hY
    have hLk : (pullback.fst (X.hom ≫ g) f ≫ k.left) ≫ (Y.hom ≫ g) =
        pullback.snd (X.hom ≫ g) f ≫ f := by
      rw [Category.assoc, Over.w_assoc, pullback.condition]
    have hRk : (pullback.fst X.hom f' ≫ k.left) ≫ Y.hom =
        pullback.snd X.hom f' ≫ f' := by
      rw [Category.assoc, Over.w k, pullback.condition]
    change
      (pullback.lift (pullback.fst (X.hom ≫ g) f ≫ k.left)
        (pullback.snd (X.hom ≫ g) f) hLk ≫ eY.hom) =
      (eX.hom ≫ pullback.lift (pullback.fst X.hom f' ≫ k.left)
        (pullback.snd X.hom f') hRk)
    apply hY.hom_ext
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_fst _ _ hLY hY,
        pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
        IsPullback.isoIsPullback_hom_fst _ _ hLX hX]
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_snd _ _ hLY hY,
        pullback.lift_snd, pullback.lift_snd_assoc, IsPullback.isoIsPullback_hom_snd _ _ hLX hX]

end CategoryTheory
