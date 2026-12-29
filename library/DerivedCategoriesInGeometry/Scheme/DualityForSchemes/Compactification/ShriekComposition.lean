/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.CompositionChase
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.CompositionData
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChangeHorizontal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestrictionBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekRefinementBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChangeRestrictionComparison

/-!
# The canonical isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!` of Tag 0ATX

In the situation of [Stacks, Tag 0F42] let `f : X ⟶ Y` and `g : Y ⟶ Z` be composable morphisms of
`AlgebraicGeometry.FTS S` over a Noetherian `S`. [Stacks, Tag 0ATX] says that there is a canonical
isomorphism `(g ∘ f)^! → f^! ∘ g^!`. This file carries out the source's proof.

*The construction.* A choice `D : DCAG.Duality.CompositionData f g` is a compactification
`i : Y ⟶ Ȳ` of `Y` over `Z` together with a compactification `X ⟶ X̄` of `X` over `Ȳ`; it
determines the compactification `X ⟶ X̄ ⟶ Z` of `g ∘ f` and the compactification `X ⟶ U ⟶ Y` of
`f`, where `U` is the inverse image of `Y` in `X̄`. The source's map

  `(g ∘ f)^! = (j' ∘ j)^* ∘ ā ∘ b̄ = j^* ∘ (j')^* ∘ ā ∘ b̄ ⟶ j^* ∘ ā' ∘ i^* ∘ b̄ = f^! ∘ g^!`

is `DCAG.Duality.CompositionData.compMap`, with `γ : (j')^* ∘ ā ⟶ ā' ∘ i^*` the base change map
of [Stacks, Tag 0AA6] for the cartesian square `U ⟶ X̄` over `Y ⟶ Ȳ`
(`DCAG.Duality.CompositionData.baseChange`) and `ā ∘ b̄` read as `(X̄ ⟶ Z)^×` through the
comparison of [Stacks, Tag 0ATX] for the twisted inverse image. On `D⁺_QCoh(𝒪_Z)` it is invertible
by [Stacks, Tag 0A9P], which is the isomorphism `DCAG.Duality.CompositionData.compIso`.

*Independence of the choice.* For a morphism of choices with dense source the source compares the
two maps through the squares `A, …, F` of its proof; that diagram chase, with every functor and
transformation a variable, is `DCAG.Duality.compositionChase`, whose inputs are
[Stacks, Tag 0ATR] (`DCAG.Duality.CompositionData.Hom.h₁`), [Stacks, Tag 0ATQ] twice (`h₂`,
`h₃`), the identification of the two stacks (`h₄`) and two coherences of the comparison of
[Stacks, Tag 0ATX] for the twisted inverse image (`h₅`, `h₆`). The result is
`DCAG.Duality.CompositionData.Hom.naturality`, read as an identity of isomorphisms out of
`D⁺_QCoh(𝒪_Z)` in `DCAG.Duality.CompositionData.Hom.compIso_naturality`. Two choices are
dominated by a third (`DCAG.Duality.CompositionData.exists_hom_hom`), so the isomorphisms of any
two choices agree through the canonical comparisons of [Stacks, Tag 0AA0]
(`DCAG.Duality.CompositionData.compIso_independent`).

*The canonical isomorphism.* `DCAG.Duality.upperShriekCompIsoAtModel` is the isomorphism at
arbitrary compactifications of `g ∘ f`, `f` and `g`, read through the comparisons of
[Stacks, Tag 0AA0] from a choice through the given compactification of `g` (which exists by
[Stacks, Tag 0A9Z]). It agrees with the source's construction for **every** choice
(`DCAG.Duality.upperShriekCompIsoAtModel_choice`) and is compatible with the comparisons of
[Stacks, Tag 0AA0] in all three compactifications
(`DCAG.Duality.upperShriekCompIsoAtModel_naturality`) — which is what "canonical" means in the
source.

## Implementation notes

*The spelling.* The functors are written through the abbreviations `DCAG.Duality.tw` and
`DCAG.Duality.pb` for morphisms of Noetherian schemes, and every morphism with the type it has in
the construction (`CompositionData.topImm`, `CompositionData.baseImm`, …). Comparisons between
this spelling and the one of the compactification API are made once, at the level of isomorphisms
or natural transformations (`refinementIso_outer_hom` and its siblings, `compIso`), never at the
level of components: a conversion read through `.app` makes the kernel reduce the derived functors
and does not fit a declaration's budget. Every component-level identity is proved with the
categories as variables (`DCAG.Duality.compositionChase`, `DCAG.Duality.naturalityShape`,
`DCAG.Duality.isoNaturalityShape`, …) and instantiated.

## References

* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0AA0](https://stacks.math.columbia.edu/tag/0AA0)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
* [Stacks Project, Tag 0ATQ](https://stacks.math.columbia.edu/tag/0ATQ)
* [Stacks Project, Tag 0ATR](https://stacks.math.columbia.edu/tag/0ATR)
* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
* [Stacks Project, Tag 0A9Z](https://stacks.math.columbia.edu/tag/0A9Z)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u

namespace DCAG.Duality

/-! ### Twisted inverse image and derived pullback between Noetherian schemes -/

/-- The source of `Over.mk h` is the source of `h`. -/
instance isNoetherian_overMk_left {A B : Scheme.{u}} [IsNoetherian A] (h : A ⟶ B) :
    IsNoetherian (Over.mk h).left :=
  inferInstanceAs (IsNoetherian A)

section Noetherian

variable {A B : Scheme.{u}} [IsNoetherian A] [IsNoetherian B] (h : A ⟶ B)

/-- [Stacks, Tag 08D5] part (1) for a morphism of Noetherian schemes. -/
theorem noethPush : ∀ (K : quasiCoherentDerivedCategory A) (i : ℤ),
    ((DerivedCategory.homologyFunctor B.Modules i).obj
      ((derivedPushforward h).obj K.obj)).IsQuasicoherent :=
  let : QuasiSeparated h := QuasiSeparated.of_quasiSeparatedSpace h
  isQuasicoherent_homology_derivedPushforward_of_qcqs h

/-- [Stacks, Tag 0A9E] for a morphism of Noetherian schemes. -/
theorem noethAdj : (quasiCoherentDerivedPushforward h (noethPush h)).IsLeftAdjoint :=
  let : QuasiSeparated h := QuasiSeparated.of_quasiSeparatedSpace h
  isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward h

/-- The twisted inverse image `h^×` of a morphism of Noetherian schemes. -/
abbrev tw : quasiCoherentDerivedCategory B ⥤ quasiCoherentDerivedCategory A :=
  letI := noethAdj h
  twistedInverseImage h (noethPush h)

/-- The derived pullback `Lh^*` on the quasi-coherent derived categories. -/
abbrev pb : quasiCoherentDerivedCategory B ⥤ quasiCoherentDerivedCategory A :=
  quasiCoherentDerivedPullback h (isQuasicoherent_homology_derivedPullback' h)

end Noetherian

section NoetherianMaps

variable {A B C : Scheme.{u}} [IsNoetherian A] [IsNoetherian B] [IsNoetherian C]

/-- The comparison `(a ≫ b)^× ≅ b^× ⋙ a^×` of [Stacks, Tag 0ATX] for the twisted inverse image,
between Noetherian schemes. -/
abbrev compN (a : A ⟶ B) (b : B ⟶ C) : tw (a ≫ b) ≅ tw b ⋙ tw a :=
  letI := noethAdj a
  letI := noethAdj b
  letI := noethAdj (a ≫ b)
  twistedInverseImageCompIso a b (noethPush a) (noethPush b) (noethPush (a ≫ b))

/-- The identification of the derived pullbacks along two equal morphisms. -/
abbrev pbCongrN {a a' : A ⟶ B} (e : a = a') : pb a ≅ pb a' :=
  eqToIso (by subst e; rfl)

/-- The composition formula `Lb^* ⋙ La^* ≅ L(a ≫ b)^*` between Noetherian schemes. -/
abbrev pbCompN (a : A ⟶ B) (b : B ⟶ C) : pb b ⋙ pb a ≅ pb (a ≫ b) :=
  quasiCoherentDerivedPullbackCompIsoConj a b (noethPush a) (noethPush b) (noethPush (a ≫ b))
    (isQuasicoherent_homology_derivedPullback' a) (isQuasicoherent_homology_derivedPullback' b)
    (isQuasicoherent_homology_derivedPullback' (a ≫ b))

omit [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B] in
/-- The transport along a reflexivity is the identity. -/
@[simp]
theorem pbCongrN_self {a : A ⟶ B} (e : a = a) : pbCongrN e = Iso.refl _ := rfl

end NoetherianMaps

section BaseChangeN

variable {X' X Y' Y : Scheme.{u}} [IsNoetherian X'] [IsNoetherian X] [IsNoetherian Y']
  [IsNoetherian Y]

/-- The transformation `ξ` of [Stacks, Tag 0A9K] for a cartesian square of Noetherian schemes. -/
abbrev xiN {t : X' ⟶ X} {l : X' ⟶ Y'} {r : X ⟶ Y} {b : Y' ⟶ Y} (sq : IsPullback t l r b) :=
  letI := noethAdj r
  letI := noethAdj l
  twistedInverseImagePushforwardBaseChange t l r b (noethPush t) (noethPush r) (noethPush l)
    (noethPush b) sq

/-- The base change map of [Stacks, Tag 0AA6] for a cartesian square of Noetherian schemes. -/
abbrev bcN {t : X' ⟶ X} {l : X' ⟶ Y'} {r : X ⟶ Y} {b : Y' ⟶ Y} (sq : IsPullback t l r b)
    [IsIso (xiN sq)] : tw r ⋙ pb t ⟶ pb b ⋙ tw l :=
  letI := noethAdj r
  letI := noethAdj l
  twistedInverseImageBaseChangeMap t l r b (noethPush t) (noethPush r) (noethPush l)
    (noethPush b) sq

/-- **[Stacks, Tag 0A9K] for a cartesian square of Noetherian schemes whose horizontal edges are
open immersions.** -/
instance isIso_xiN_of_isOpenImmersion {t : X' ⟶ X} {l : X' ⟶ Y'} {r : X ⟶ Y} {b : Y' ⟶ Y}
    [IsOpenImmersion t] [IsOpenImmersion b] (sq : IsPullback t l r b) : IsIso (xiN sq) :=
  letI := noethAdj r
  letI := noethAdj l
  OpenImmersion.isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion t l r b
    (noethPush t) (noethPush r) (noethPush l) (noethPush b) sq

/-- The base change map of [Stacks, Tag 0AA6] for a cartesian square of Noetherian schemes whose
horizontal edges are open immersions, where [Stacks, Tag 0A9K] supplies the invertibility of
`ξ`. -/
abbrev bcO {t : X' ⟶ X} {l : X' ⟶ Y'} {r : X ⟶ Y} {b : Y' ⟶ Y} [IsOpenImmersion t]
    [IsOpenImmersion b] (sq : IsPullback t l r b) : tw r ⋙ pb t ⟶ pb b ⋙ tw l :=
  @bcN _ _ _ _ _ _ _ _ t l r b sq (isIso_xiN_of_isOpenImmersion sq)

end BaseChangeN

/-- **Derived pullback along an open immersion preserves bounded-below cohomology**: it is exact,
so its cohomology sheaves are the restrictions of those of the object. -/
theorem isBoundedBelow_pb_obj {A B : Scheme.{u}} [IsNoetherian A] [IsNoetherian B] (j : A ⟶ B)
    [IsOpenImmersion j] (M : quasiCoherentDerivedCategory B)
    (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    DerivedCategoryB.IsBoundedBelow ((pb j).obj M).obj := by
  obtain ⟨n₀, h⟩ := hM
  have := pullback_preservesFiniteLimits_of_isOpenImmersion j
  exact ⟨n₀, fun n hn => ((Scheme.Modules.pullback j).map_isZero (h n hn)).of_iso
    (homologyDerivedPullbackIso j M.obj n).symm⟩

variable {S : Scheme.{u}} [IsNoetherian S] {X Y Z : FTS S} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace CompositionData

variable (D : CompositionData f g)

/-- `U` is Noetherian. -/
instance : IsNoetherian D.innerSpace := inferInstanceAs (IsNoetherian D.inner.space)

/-- `U ⟶ X̄` is an open immersion. -/
instance : IsOpenImmersion D.innerFst := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))

/-- `U ⟶ X̄` is an open immersion, with source spelled as the ambient scheme of `D.inner`. -/
instance : @IsOpenImmersion D.inner.space D.top.space D.innerFst :=
  inferInstanceAs (IsOpenImmersion (pullback.fst _ _))

/-- **`(j' ∘ j)^* = j^* ∘ (j')^*`**: the derived pullback along the open immersion of `X` into
`X̄` is the derived pullback along `X ⟶ U` after the one along `U ⟶ X̄`. -/
def restrictCompIso : pb D.topImm ≅ pb D.innerFst ⋙ pb D.innerImmersion :=
  pbCongrN D.innerImmersion_fst.symm ≪≫ (pbCompN D.innerImmersion D.innerFst).symm

/-- **The base change map `γ : (j')^* ∘ ā ⟶ ā' ∘ i^*` of the proof of [Stacks, Tag 0ATX]**, for the
cartesian square `U ⟶ X̄` over `Y ⟶ Ȳ`: the base change map of [Stacks, Tag 0AA6], which along an
open immersion is the map (0A9L) of the source. -/
def baseChange : tw D.top.toBase ⋙ pb D.innerFst ⟶ pb D.baseImm ⋙ tw D.innerSnd :=
  bcO D.isPullback_innerFst

/-- **The comparison `(g ∘ f)^! ⟶ f^! ∘ g^!` of [Stacks, Tag 0ATX] for one choice**, on the
whole of `D_QCoh(𝒪_Z)`:

  `(j' ∘ j)^* ∘ ā ∘ b̄ = j^* ∘ (j')^* ∘ ā ∘ b̄ ⟶ j^* ∘ ā' ∘ i^* ∘ b̄`,

where `ā ∘ b̄` is read as `(X̄ ⟶ Ȳ ⟶ Z)^×` through the comparison of [Stacks, Tag 0ATX] for the
twisted inverse image. -/
def compMap : tw (D.top.toBase ≫ D.base.toBase) ⋙ pb D.topImm ⟶
    tw D.base.toBase ⋙ pb D.baseImm ⋙ tw D.innerSnd ⋙ pb D.innerImmersion :=
  chainMap (compN D.top.toBase D.base.toBase).hom D.restrictCompIso.hom D.baseChange

/-! ### The comparison on `D⁺_QCoh(𝒪_Z)` -/

section Plus

variable (D : CompositionData f g)

/-- The base change map `γ` of the proof of [Stacks, Tag 0ATX] read on `b̄(D⁺_QCoh(𝒪_Z))`; its
invertibility is [Stacks, Tag 0A9P]. -/
abbrev baseChangePlus :=
  Functor.whiskerLeft
    (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left) ⋙ tw D.base.toBase)
    D.baseChange

/-- **[Stacks, Tag 0A9P] for the square `U ⟶ X̄` over `Y ⟶ Ȳ` of a choice**: the base change map
`γ` is invertible on `b̄(D⁺_QCoh(𝒪_Z))`. The morphism `X̄ ⟶ Ȳ` is proper, `Ȳ` is Noetherian and
`Y ⟶ Ȳ` is an open immersion, so [Stacks, Tag 0A9P] (2) applies at every bounded-below object, and
`b̄` carries `D⁺_QCoh(𝒪_Z)` into `D⁺_QCoh(𝒪_Ȳ)` by [Stacks, Tag 0A9I]. -/
instance isIso_baseChangePlus : IsIso D.baseChangePlus := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
  let := noethAdj D.top.toBase
  let := noethAdj D.innerSnd
  exact isIso_twistedInverseImageBaseChangeMap_app_of_isProper D.innerFst D.innerSnd
    D.top.toBase D.baseImm (noethPush D.innerFst) (noethPush D.top.toBase)
    (noethPush D.innerSnd) (noethPush D.baseImm) D.isPullback_innerFst _
    (isBoundedBelow_twistedInverseImage_obj D.base.toBase K.obj K.property)

/-- The comparison is invertible on `D⁺_QCoh(𝒪_Z)` as soon as `γ` is, which is
[Stacks, Tag 0A9P]. -/
instance isIso_compMapPlus :
    IsIso (Functor.whiskerLeft (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left))
      D.compMap) :=
  haveI := D.isIso_baseChangePlus
  isIso_whiskerLeft_chainMap (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left))
    (compN D.top.toBase D.base.toBase) D.restrictCompIso D.baseChange

/-- **The isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!` of [Stacks, Tag 0ATX] for one choice**, on
`D⁺_QCoh(𝒪_Z)`. -/
def compIsoPlus : compactificationUpperShriek (f ≫ g) D.outer ≅
    ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left) ⋙ (tw D.base.toBase ⋙
      pb D.baseImm ⋙ tw D.innerSnd ⋙ pb D.innerImmersion) :=
  @asIso _ _ _ _ (Functor.whiskerLeft (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left))
    D.compMap) D.isIso_compMapPlus

end Plus

end CompositionData

/-- **`g^!` maps `D⁺_QCoh(𝒪_Z)` into `D⁺_QCoh(𝒪_Y)`**: the twisted inverse image of the proper
structure morphism of a compactification preserves bounded-below cohomology by
[Stacks, Tag 0A9I], and so does derived pullback along its open immersion, which is exact. -/
theorem isBoundedBelow_compactificationUpperShriek_obj (j : CompactificationOf (Over.mk g.left))
    (K : quasiCoherentDerivedCategoryPlusAtModel Z.left) :
    DerivedCategoryB.IsBoundedBelow ((compactificationUpperShriek g j).obj K).obj :=
  isBoundedBelow_pb_obj j.immersion _
    (isBoundedBelow_twistedInverseImage_obj j.toBase K.obj K.property)

/-! ### The isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!` with `g^!` read in `D⁺_QCoh(𝒪_Y)` -/

section Lifted

namespace CompositionData

variable (D : CompositionData f g)

/-- `g^! : D⁺_QCoh(𝒪_Z) ⥤ D⁺_QCoh(𝒪_Y)` for the compactification of `g` of a choice. -/
abbrev plus :
    quasiCoherentDerivedCategoryPlusAtModel Z.left ⥤
      quasiCoherentDerivedCategoryPlusAtModel Y.left :=
  (isBoundedBelowQuasiCoherentAtModel Y.left).lift
    (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Z.left) ⋙
      (tw D.base.toBase ⋙ pb D.baseImm))
    (isBoundedBelow_compactificationUpperShriek_obj D.base)

/-- **The isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!` of [Stacks, Tag 0ATX] for one choice.** -/
def compIso : compactificationUpperShriek (f ≫ g) D.outer ≅
    D.plus ⋙ (ObjectProperty.ι (isBoundedBelowQuasiCoherentAtModel Y.left) ⋙
      (tw D.innerSnd ⋙ pb D.innerImmersion)) :=
  D.compIsoPlus

end CompositionData

/-! ### The canonical isomorphism -/

section Canonical

/-- `g^! : D⁺_QCoh(𝒪_Z) ⥤ D⁺_QCoh(𝒪_Y)` of a compactification `i` of `g`. -/
abbrev upperShriekPlusAtModel (i : CompactificationOf (Over.mk g.left)) :
    quasiCoherentDerivedCategoryPlusAtModel Z.left ⥤
      quasiCoherentDerivedCategoryPlusAtModel Y.left :=
  (isBoundedBelowQuasiCoherentAtModel Y.left).lift (compactificationUpperShriek g i)
    (isBoundedBelow_compactificationUpperShriek_obj i)

/-- The isomorphism of [Stacks, Tag 0ATX] for one choice, between the upper shriek functors of the
three compactifications the choice determines. -/
def CompositionData.compIsoAPI (D : CompositionData f g) :
    compactificationUpperShriek (f ≫ g) D.outer ≅
      upperShriekPlusAtModel D.base ⋙ compactificationUpperShriek f D.inner :=
  D.compIso

/-- **[Stacks, Tag 0ATX]: the canonical isomorphism `(g ∘ f)^! ≅ f^! ∘ g^!`**, for any
compactifications `k` of `g ∘ f`, `j` of `f` and `i` of `g`. It is the source's construction for a
choice of compactifications whose compactification of `Y` is `i` (that one exists is
[Stacks, Tag 0A9Z]), read through the canonical comparisons of [Stacks, Tag 0AA0]. -/
@[stacks 0ATX "the canonical isomorphism (g o f)^! = f^! o g^! of upper shriek functors for \
  composable morphisms f : X -> Y, g : Y -> Z of FTS S over a Noetherian S, at arbitrary \
  compactifications k of g o f, j of f and i of g, as functors out of D^+_QCoh(O_Z), with g^! \
  read in D^+_QCoh(O_Y) (DCAG 0A9I) and each f^! the functor \
  DCAG.Duality.compactificationUpperShriek of DCAG 0A9Y/0AA0. It is the source's \
  construction for a choice of compactifications through i: (j' o j)^* a b = j^* (j')^* a b -> \
  j^* a' i^* b via the base change map of DCAG 0AA6, invertible by DCAG 0A9P (2), read \
  through the canonical comparisons of DCAG 0AA0. Canonicity is proved, not assumed: \
  DCAG.Duality.upperShriekCompIsoAtModel_choice says it is the source's isomorphism for every \
  choice (the second half of the source's proof: the chase of squares A..F through DCAG 0ATQ \
  and 0ATR, and a dominating choice from DCAG 0ATU), and \
  DCAG.Duality.upperShriekCompIsoAtModel_naturality says it is compatible with the comparisons \
  of DCAG 0AA0 in all three compactifications. The compactifications are arguments, as in DCAG \
  0AA0; that they exist is DCAG 0F41"]
def upperShriekCompIsoAtModel (k : CompactificationOf (Over.mk (f ≫ g).left))
    (j : CompactificationOf (Over.mk f.left)) (i : CompactificationOf (Over.mk g.left)) :
    compactificationUpperShriek (f ≫ g) k ≅
      upperShriekPlusAtModel i ⋙ compactificationUpperShriek f j :=
  compactificationUpperShriekIso (f ≫ g) k (CompositionData.ofCompactifications k i).outer ≪≫
    (CompositionData.ofCompactifications k i).compIsoAPI ≪≫
      Functor.isoWhiskerLeft (upperShriekPlusAtModel i)
        (compactificationUpperShriekIso f (CompositionData.ofCompactifications k i).inner j)

end Canonical

end Lifted

end DCAG.Duality

end
