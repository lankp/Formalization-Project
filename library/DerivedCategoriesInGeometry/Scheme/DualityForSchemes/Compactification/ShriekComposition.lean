/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.CompositionData
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.MiddlePasting
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekIndependence

/-!
# The canonical isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!`

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes separated and of finite type over a
Noetherian scheme.  A choice of compactifications `Y ⟶ Ȳ` over `Z` and `X ⟶ X̄` over `Ȳ`, with `U =
X̄ ×_Ȳ Y`, gives the transformation

`(g ∘ f)^! = j^* ∘ (j')^* ∘ ā ∘ b̄ ⟶ j^* ∘ ā' ∘ i^* ∘ b̄ = f^! ∘ g^!`

([Stacks, Tag 0ATX]), where `j : X ⟶ U`, `j' : U ⟶ X̄` and `i : Y ⟶ Ȳ` are the open immersions, `ā`,
`b̄` and `ā'` are the twisted inverse images of `X̄ ⟶ Ȳ`, `Ȳ ⟶ Z` and `U ⟶ Y`, and the arrow is the
base change map `(j')^* ∘ ā ⟶ ā' ∘ i^*` ([Stacks, Tag 0AA6]). It is invertible on `D⁺_QCoh(𝒪_Z)`,
because `X̄ ⟶ Ȳ` is proper and the objects `b̄(K)` are bounded below ([Stacks, Tag 0A9P]).

## Main definitions

* `DCAG.Duality.CompositionData.upperShriekCompMap`: the transformation, on `D_QCoh(𝒪_Z)`.
* `DCAG.Duality.CompositionData.upperShriekCompIso`: the isomorphism on `D⁺_QCoh(𝒪_Z)`, for one
  choice.
* `DCAG.Duality.upperShriekPlusAtModel`: the functor `g^! : D⁺_QCoh(𝒪_Z) ⥤ D⁺_QCoh(𝒪_Y)`.
* `DCAG.Duality.upperShriekCompIsoAtModel`: the canonical isomorphism, for arbitrary
  compactifications of `g ∘ f`, `f` and `g`.

## Main results

* `DCAG.Duality.isBoundedBelow_compactificationUpperShriek_obj`: `g^!` maps `D⁺_QCoh(𝒪_Z)` into
  `D⁺_QCoh(𝒪_Y)`.

## References

* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0AA0](https://stacks.math.columbia.edu/tag/0AA0)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
* [Stacks Project, Tag 0A9Z](https://stacks.math.columbia.edu/tag/0A9Z)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y Z : FTS S} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace CompositionData

variable (D : CompositionData f g)

/-- `U` is Noetherian. -/
instance : IsNoetherian D.innerSpace := inferInstanceAs (IsNoetherian D.inner.space)

/-- `U ⟶ X̄` is an open immersion. -/
instance : IsOpenImmersion D.innerFst := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))

/-- The isomorphism `(j' ∘ j)^* ≅ j^* ∘ (j')^*` for the open immersions `j : X ⟶ U` and
`j' : U ⟶ X̄`. -/
def restrictCompIso : noetherianDerivedPullback D.topImmersion ≅
    noetherianDerivedPullback D.innerFst ⋙ noetherianDerivedPullback D.innerImmersion :=
  eqToIso (congrArg noetherianDerivedPullback D.innerImmersion_fst.symm) ≪≫
    (noetherianDerivedPullbackCompIso D.innerImmersion D.innerFst).symm

/-- **The base change map `(j')^* ∘ ā ⟶ ā' ∘ i^*`** ([Stacks, Tag 0AA6]) for the cartesian square
`U ⟶ X̄` over `Y ⟶ Ȳ`. -/
def baseChange : noetherianTwistedInverseImage D.top.toBase ⋙ noetherianDerivedPullback D.innerFst ⟶
    noetherianDerivedPullback D.baseImmersion ⋙ noetherianTwistedInverseImage D.innerSnd :=
  openImmersionBaseChangeMap D.isPullback_innerFst

/-- **The transformation `(g ∘ f)^! ⟶ f^! ∘ g^!` for one choice of compactifications**, on
`D_QCoh(𝒪_Z)` ([Stacks, Tag 0ATX]). -/
def upperShriekCompMap :
    noetherianTwistedInverseImage (D.top.toBase ≫ D.base.toBase) ⋙
        noetherianDerivedPullback D.topImmersion ⟶
      noetherianTwistedInverseImage D.base.toBase ⋙ noetherianDerivedPullback D.baseImmersion ⋙
        noetherianTwistedInverseImage D.innerSnd ⋙ noetherianDerivedPullback D.innerImmersion :=
  NatTrans.pasteMiddle (noetherianTwistedInverseImageCompIso D.top.toBase D.base.toBase).hom
    D.restrictCompIso.hom D.baseChange

/-- **The base change map is invertible on `b̄(D⁺_QCoh(𝒪_Z))`**: these objects are bounded below
(`DCAG.Duality.exists_isGE_twistedInverseImage_obj`), and on bounded below objects base change along
an open immersion is invertible ([Stacks, Tag 0A9P], part (2)). -/
instance isIso_baseChangePlus :
    IsIso (Functor.whiskerLeft (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left) ⋙
      noetherianTwistedInverseImage D.base.toBase) D.baseChange) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun K ↦ isIso_openImmersionBaseChangeMap_app D.isPullback_innerFst _
    (isBoundedBelow_twistedInverseImage_obj D.base.toBase K.obj K.property)

/-- **The transformation `(g ∘ f)^! ⟶ f^! ∘ g^!` is invertible on `D⁺_QCoh(𝒪_Z)`.** -/
instance isIso_upperShriekCompMapPlus :
    IsIso (Functor.whiskerLeft (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left))
      D.upperShriekCompMap) :=
  NatTrans.isIso_whiskerLeft_pasteMiddle _
    (noetherianTwistedInverseImageCompIso D.top.toBase D.base.toBase) D.restrictCompIso D.baseChange

/-- The isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!` for one choice, on `D⁺_QCoh(𝒪_Z)`, written with the
functors that make up `f^!` and `g^!`. -/
def upperShriekCompIsoPlus : compactificationUpperShriek (f ≫ g) D.outer ≅
    ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left) ⋙
      (noetherianTwistedInverseImage D.base.toBase ⋙ noetherianDerivedPullback D.baseImmersion ⋙
        noetherianTwistedInverseImage D.innerSnd ⋙ noetherianDerivedPullback D.innerImmersion) :=
  letI e := asIso (Functor.whiskerLeft
    (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left)) D.upperShriekCompMap)
  e

end CompositionData

/-- **`g^!` maps `D⁺_QCoh(𝒪_Z)` into `D⁺_QCoh(𝒪_Y)`**, by
`DCAG.Duality.exists_isGE_twistedInverseImage_obj` and the exactness of the restriction to an open
subscheme. -/
theorem isBoundedBelow_compactificationUpperShriek_obj (j : CompactificationOf (Over.mk g.left))
    (K : quasiCoherentDerivedCategoryPlusAtModel Z.left) :
    DerivedCategoryB.IsBoundedBelow ((compactificationUpperShriek g j).obj K).obj :=
  isBoundedBelow_noetherianDerivedPullback_obj j.immersion _
    (isBoundedBelow_twistedInverseImage_obj j.toBase K.obj K.property)

/-- **The functor `g^! : D⁺_QCoh(𝒪_Z) ⥤ D⁺_QCoh(𝒪_Y)`** of a compactification `i` of `g`. -/
abbrev upperShriekPlusAtModel (i : CompactificationOf (Over.mk g.left)) :
    quasiCoherentDerivedCategoryPlusAtModel Z.left ⥤
      quasiCoherentDerivedCategoryPlusAtModel Y.left :=
  (isBoundedBelowQuasiCoherentAtModel Y.left).lift (compactificationUpperShriek g i)
    (isBoundedBelow_compactificationUpperShriek_obj i)

/-- **The isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!` for one choice of compactifications**, on
`D⁺_QCoh(𝒪_Z)`, with the three compactifications the choice gives ([Stacks, Tag 0ATX]). -/
def CompositionData.upperShriekCompIso (D : CompositionData f g) :
    compactificationUpperShriek (f ≫ g) D.outer ≅
      upperShriekPlusAtModel D.base ⋙ compactificationUpperShriek f D.inner :=
  D.upperShriekCompIsoPlus

/-- **[Stacks, Tag 0ATX]: the canonical isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!`**, for compactifications
`k` of `g ∘ f`, `j` of `f` and `i` of `g`.  It is the isomorphism for a choice whose
compactification of `Y` is `i`, read through the canonical isomorphisms between the upper shriek
functors of two compactifications. -/
@[stacks 0ATX]
def upperShriekCompIsoAtModel (k : CompactificationOf (Over.mk (f ≫ g).left))
    (j : CompactificationOf (Over.mk f.left)) (i : CompactificationOf (Over.mk g.left)) :
    compactificationUpperShriek (f ≫ g) k ≅
      upperShriekPlusAtModel i ⋙ compactificationUpperShriek f j :=
  compactificationUpperShriekIso (f ≫ g) k (CompositionData.ofCompactifications k i).outer ≪≫
    (CompositionData.ofCompactifications k i).upperShriekCompIso ≪≫
      Functor.isoWhiskerLeft (upperShriekPlusAtModel i)
        (compactificationUpperShriekIso f (CompositionData.ofCompactifications k i).inner j)

end DCAG.Duality

end
