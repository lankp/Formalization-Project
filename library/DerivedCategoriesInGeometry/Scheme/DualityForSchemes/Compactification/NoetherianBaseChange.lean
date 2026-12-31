/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/ShriekComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the part on Noetherian schemes, in
a module of its own; names, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestrictionBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChangeHorizontal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChangeRestrictionComparison
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality

/-!
# Twisted inverse image and base change between Noetherian schemes

A morphism `h` of Noetherian schemes is quasi-compact and quasi-separated.  So `Rh_*` maps `D_QCoh`
into `D_QCoh`, with a right adjoint `h^×`, and the constructions with `h^×` and `Lh^*` need no
further hypothesis.

## Main definitions

* `DCAG.Duality.noetherianTwistedInverseImage`: the functor `h^×`.
* `DCAG.Duality.noetherianDerivedPullback`: the functor `Lh^*`.
* `DCAG.Duality.noetherianTwistedInverseImageCompIso`,
  `DCAG.Duality.noetherianDerivedPullbackCompIso`: both are compatible with composition.
* `DCAG.Duality.openImmersionBaseChangeMap`: the base change map `Lt^* ∘ r^× ⟶ l^× ∘ Lb^*` for a
  cartesian square whose horizontal edges are open immersions.

## Main results

* `DCAG.Duality.isIso_noetherianPushforwardBaseChange_of_isOpenImmersion`: `Rt_* ∘ l^× ≅ r^× ∘ Rb_*`
  for these squares ([Stacks, Tag 0A9K]).
* `DCAG.Duality.isIso_openImmersionBaseChangeMap_app`: if `r` is proper, the base change map for
  these squares is an isomorphism on bounded below objects ([Stacks, Tag 0A9P]).
* `DCAG.Duality.isBoundedBelow_noetherianDerivedPullback_obj`: `Lh^*` of an open immersion preserves
  bounded below cohomology.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0A9P](https://stacks.math.columbia.edu/tag/0A9P)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u

namespace DCAG.Duality

/-- The source of `Over.mk h` is Noetherian if the source of `h` is. -/
instance isNoetherian_overMk_left {A B : Scheme.{u}} [IsNoetherian A] (h : A ⟶ B) :
    IsNoetherian (Over.mk h).left :=
  inferInstanceAs (IsNoetherian A)

section

variable {A B : Scheme.{u}} [IsNoetherian A] [IsNoetherian B] (h : A ⟶ B)

/-- `Rh_*` maps `D_QCoh` into `D_QCoh`: [Stacks, Tag 08D5], part (1), between Noetherian schemes. -/
theorem isQuasicoherent_homology_derivedPushforward_of_isNoetherian
    (K : quasiCoherentDerivedCategory A) (i : ℤ) :
    ((DerivedCategory.homologyFunctor B.Modules i).obj
      ((derivedPushforward h).obj K.obj)).IsQuasicoherent :=
  have : QuasiSeparated h := QuasiSeparated.of_quasiSeparatedSpace h
  isQuasicoherent_homology_derivedPushforward_of_qcqs h K i

/-- `Rh_*` has a right adjoint on `D_QCoh`: [Stacks, Tag 0A9E] between Noetherian schemes. -/
theorem isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian :
    (quasiCoherentDerivedPushforward h
      (isQuasicoherent_homology_derivedPushforward_of_isNoetherian h)).IsLeftAdjoint :=
  have : QuasiSeparated h := QuasiSeparated.of_quasiSeparatedSpace h
  isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward h

/-- The twisted inverse image `h^×` of a morphism of Noetherian schemes. -/
abbrev noetherianTwistedInverseImage :
    quasiCoherentDerivedCategory B ⥤ quasiCoherentDerivedCategory A :=
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian h
  twistedInverseImage h (isQuasicoherent_homology_derivedPushforward_of_isNoetherian h)

/-- The derived pullback `Lh^*` on the derived categories with quasi-coherent cohomology. -/
abbrev noetherianDerivedPullback :
    quasiCoherentDerivedCategory B ⥤ quasiCoherentDerivedCategory A :=
  quasiCoherentDerivedPullback h (isQuasicoherent_homology_derivedPullback' h)

end

section Composition

variable {A B C : Scheme.{u}} [IsNoetherian A] [IsNoetherian B] [IsNoetherian C]

/-- The isomorphism `(a ≫ b)^× ≅ a^× ∘ b^×` for morphisms of Noetherian schemes. -/
abbrev noetherianTwistedInverseImageCompIso (a : A ⟶ B) (b : B ⟶ C) :
    noetherianTwistedInverseImage (a ≫ b) ≅
      noetherianTwistedInverseImage b ⋙ noetherianTwistedInverseImage a :=
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian a
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian b
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian (a ≫ b)
  twistedInverseImageCompIso a b (isQuasicoherent_homology_derivedPushforward_of_isNoetherian a)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian b)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian (a ≫ b))

/-- The isomorphism `Lb^* ⋙ La^* ≅ L(a ≫ b)^*` between Noetherian schemes. -/
abbrev noetherianDerivedPullbackCompIso (a : A ⟶ B) (b : B ⟶ C) :
    noetherianDerivedPullback b ⋙ noetherianDerivedPullback a ≅
      noetherianDerivedPullback (a ≫ b) :=
  quasiCoherentDerivedPullbackCompIsoConj a b
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian a)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian b)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian (a ≫ b))
    (isQuasicoherent_homology_derivedPullback' a) (isQuasicoherent_homology_derivedPullback' b)
    (isQuasicoherent_homology_derivedPullback' (a ≫ b))

end Composition

section BaseChange

variable {X' X Y' Y : Scheme.{u}} [IsNoetherian X'] [IsNoetherian X] [IsNoetherian Y']
  [IsNoetherian Y] {t : X' ⟶ X} {l : X' ⟶ Y'} {r : X ⟶ Y} {b : Y' ⟶ Y}

/-- The transformation `Rt_* ∘ l^× ⟶ r^× ∘ Rb_*` ([Stacks, Tag 0A9K]) for a cartesian square of
Noetherian schemes. -/
abbrev noetherianPushforwardBaseChange (sq : IsPullback t l r b) :=
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian r
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian l
  twistedInverseImagePushforwardBaseChange t l r b
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian t)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian r)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian l)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian b) sq

/-- The base change map `Lt^* ∘ r^× ⟶ l^× ∘ Lb^*` ([Stacks, Tag 0AA6]) for a cartesian square of
Noetherian schemes. -/
abbrev noetherianBaseChangeMap (sq : IsPullback t l r b)
    [IsIso (noetherianPushforwardBaseChange sq)] :
    noetherianTwistedInverseImage r ⋙ noetherianDerivedPullback t ⟶
      noetherianDerivedPullback b ⋙ noetherianTwistedInverseImage l :=
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian r
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian l
  twistedInverseImageBaseChangeMap t l r b
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian t)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian r)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian l)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian b) sq

variable [IsOpenImmersion t] [IsOpenImmersion b]

/-- **[Stacks, Tag 0A9K]** for a cartesian square of Noetherian schemes whose horizontal edges are
open immersions. -/
instance isIso_noetherianPushforwardBaseChange_of_isOpenImmersion (sq : IsPullback t l r b) :
    IsIso (noetherianPushforwardBaseChange sq) :=
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian r
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian l
  OpenImmersion.isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion t l r b
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian t)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian r)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian l)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian b) sq

/-- The base change map `Lt^* ∘ r^× ⟶ l^× ∘ Lb^*` for a cartesian square of Noetherian schemes whose
horizontal edges are open immersions. -/
abbrev openImmersionBaseChangeMap (sq : IsPullback t l r b) :
    noetherianTwistedInverseImage r ⋙ noetherianDerivedPullback t ⟶
      noetherianDerivedPullback b ⋙ noetherianTwistedInverseImage l :=
  have := isIso_noetherianPushforwardBaseChange_of_isOpenImmersion sq
  noetherianBaseChangeMap sq

/-- **[Stacks, Tag 0A9P]**, part (2), for a cartesian square of Noetherian schemes whose horizontal
edges are open immersions and whose right edge is proper: the base change map is invertible at each
object with bounded below cohomology. -/
theorem isIso_openImmersionBaseChangeMap_app [IsProper r] (sq : IsPullback t l r b)
    (M : quasiCoherentDerivedCategory Y) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    IsIso ((openImmersionBaseChangeMap sq).app M) :=
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian r
  letI := isLeftAdjoint_quasiCoherentDerivedPushforward_of_isNoetherian l
  isIso_twistedInverseImageBaseChangeMap_app_of_isProper t l r b
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian t)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian r)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian l)
    (isQuasicoherent_homology_derivedPushforward_of_isNoetherian b) sq M hM

end BaseChange

/-- **The derived pullback along an open immersion preserves bounded below cohomology.** -/
theorem isBoundedBelow_noetherianDerivedPullback_obj {A B : Scheme.{u}} (j : A ⟶ B)
    [IsOpenImmersion j] (M : quasiCoherentDerivedCategory B)
    (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    DerivedCategoryB.IsBoundedBelow ((noetherianDerivedPullback j).obj M).obj := by
  obtain ⟨n₀, h⟩ := hM
  have := pullback_preservesFiniteLimits_of_isOpenImmersion j
  exact ⟨n₀, fun n hn ↦ ((Scheme.Modules.pullback j).map_isZero (h n hn)).of_iso
    (homologyDerivedPullbackIso j M.obj n).symm⟩

end DCAG.Duality

end
