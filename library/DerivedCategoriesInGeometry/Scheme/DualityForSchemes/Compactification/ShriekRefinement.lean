/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekRefinementComparison.lean
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekRefinementXi.lean
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekRefinementBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files joined; reduced to the
declarations that this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.NoetherianBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.RefinementSquare
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekOfCompactification
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow

/-!
# The upper shriek functors of two compactifications joined by a morphism

Let `f : X ⟶ Y` be a morphism of schemes separated and of finite type over a Noetherian scheme `S`,
and `g : j ⟶ k` an interior-preserving morphism of compactifications of `X` over `Y`, with
underlying morphism `G : X̄₁ ⟶ X̄₂` of ambient schemes.  With `ā₁`, `ā₂` the twisted inverse images
of `X̄₁ ⟶ Y` and `X̄₂ ⟶ Y`, the functors `f^!` of `j` and `k` are compared by ([Stacks, Tag 0AA0])

```
α_g : j₁^* ∘ ā₁ ≅ j₁^* ∘ G^× ∘ ā₂ ≅ j₂^* ∘ ā₂.
```

The first step is `ā₁ ≅ G^× ∘ ā₂` ([Stacks, Tag 0ATX]).  The second is the base change map
([Stacks, Tag 0AA6]) for the cartesian square of `g`, invertible on bounded below objects
([Stacks, Tag 0A9P]).

## Main definitions

* `DCAG.Duality.refinementTwisted`: the functor `G^×`.
* `DCAG.Duality.refinementTwistedCompIso`: the isomorphism `ā₁ ≅ G^× ∘ ā₂`.
* `DCAG.Duality.refinementBaseChange`: the base change map for the square of `g`.
* `DCAG.Duality.refinementIso`: the isomorphism `α_g`.

## Main results

* `DCAG.Duality.isIso_refinementBaseChangePlus`: the base change map is invertible on
  `ā₂(D⁺_QCoh(𝒪_Y))`.

## References

* [Stacks Project, Tag 0AA0](https://stacks.math.columbia.edu/tag/0AA0)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : FTS S} (f : X ⟶ Y)
  {j k : CompactificationOf (Over.mk f.left)} (g : j ⟶ k)

/-- The twisted inverse image `G^×` of the morphism of ambient schemes underlying a morphism of
compactifications. -/
def refinementTwisted :
    quasiCoherentDerivedCategory k.space ⥤ quasiCoherentDerivedCategory j.space :=
  noetherianTwistedInverseImage (CompactificationOf.Hom.map g)

/-- **The isomorphism `ā₁ ≅ G^× ∘ ā₂`** ([Stacks, Tag 0ATX]) for a morphism of compactifications:
the structure morphism of the source is `G` followed by that of the target. -/
def refinementTwistedCompIso :
    compactificationTwisted f j ≅ compactificationTwisted f k ⋙ refinementTwisted f g :=
  eqToIso (congrArg noetherianTwistedInverseImage (CompactificationOf.homMap_comp_toBase g).symm) ≪≫
    noetherianTwistedInverseImageCompIso (CompactificationOf.Hom.map g) k.toBase

/-- **The base change map `j₁^* ∘ G^× ⟶ (𝟙_X)^× ∘ j₂^*`** ([Stacks, Tag 0AA6]) for the cartesian
square of an interior-preserving morphism of compactifications. -/
def refinementBaseChange (hg : CompactificationOf.PreservesInterior g) :
    refinementTwisted f g ⋙ compactificationRestrict f j ⟶
      compactificationRestrict f k ⋙ noetherianTwistedInverseImage (𝟙 X.left) :=
  openImmersionBaseChangeMap (CompactificationOf.isPullback_of_preservesInterior g hg).flip

/-- **The base change map of an interior-preserving morphism of compactifications is invertible on
`ā₂(D⁺_QCoh(𝒪_Y))`**: these objects are bounded below
(`DCAG.Duality.exists_isGE_twistedInverseImage_obj`), and on bounded below objects base change along
an open immersion is invertible ([Stacks, Tag 0A9P], part (2)). -/
instance isIso_refinementBaseChangePlus (hg : CompactificationOf.PreservesInterior g) :
    IsIso (Functor.whiskerLeft (compactificationTwistedPlus f k)
      (refinementBaseChange f g hg)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  have := CompactificationOf.isProper_homMap g
  exact isIso_openImmersionBaseChangeMap_app
    (CompactificationOf.isPullback_of_preservesInterior g hg).flip _
    (isBoundedBelow_twistedInverseImage_obj k.toBase K.obj K.property)

/-- **The isomorphism `α_g : f^!_j ≅ f^!_k`** of an interior-preserving morphism `g : j ⟶ k` of
compactifications, on `D⁺_QCoh(𝒪_Y)`: the isomorphism `ā₁ ≅ G^× ∘ ā₂`, then the base change map,
then the isomorphism of `(𝟙_X)^×` with the identity functor. -/
def refinementIso (hg : CompactificationOf.PreservesInterior g) :
    compactificationUpperShriek f j ≅ compactificationUpperShriek f k :=
  isoWhiskerRight
      (isoWhiskerLeft (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Y.left))
        (refinementTwistedCompIso f g))
      (compactificationRestrict f j) ≪≫
    associator (compactificationTwistedPlus f k) (refinementTwisted f g)
      (compactificationRestrict f j) ≪≫
    asIso (Functor.whiskerLeft (compactificationTwistedPlus f k) (refinementBaseChange f g hg)) ≪≫
    isoWhiskerLeft (compactificationTwistedPlus f k)
      (isoWhiskerLeft (compactificationRestrict f k)
          (twistedInverseImageIdIso X.left
            (isQuasicoherent_homology_derivedPushforward_of_isNoetherian (𝟙 X.left))) ≪≫
        rightUnitor (compactificationRestrict f k))

end DCAG.Duality

end
