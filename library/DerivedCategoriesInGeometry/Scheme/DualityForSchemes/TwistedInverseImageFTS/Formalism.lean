/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/Formalism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Whiskering
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedDualizingTransitivity
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Associativity
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersionRestriction

/-!
# The upper shriek formalism of a choice of compactifications

The structure `DCAG.Duality.UpperShriek` bundles a functor `f^!` for every separated finite-type
morphism `f` with Noetherian target, the comparisons `k^! ≅ f^! ∘ g^!` of [Stacks, Tag 0ATX] for
factorizations `k = g ∘ f`, the unit `(𝟙_X)^! ≅ 𝟭`, and the associativity and unit laws of
[Stacks, Tag 0ATY]. This file constructs it on `D⁺_QCoh` from compactification data: a
compactification of every such morphism, which is exactly what Nagata's theorem [Stacks, Tag 0F41]
provides.

## Main definitions

* `DCAG.Duality.ftsOf`, `DCAG.Duality.ftsHomOf`: a separated finite-type morphism read as an
  object, and a morphism over the base read as a morphism, of `FTS_S`.
* `DCAG.Duality.UpperShriek.ofCompactifications`: the upper shriek formalism on `D⁺_QCoh`
  attached to a compactification of every shriekable morphism. The functors are those of
  [Stacks, Tag 0A9Y], the comparisons those of [Stacks, Tag 0ATX] and the coherence is
  `DCAG.Duality.upperShriekFactorIso_assoc`.
* `DCAG.Duality.UpperShriek.shriekOfIsoOfIsOpenImmersion`: for an open immersion `j`, `j^!` is
  restriction on `D⁺_QCoh` at any compactification ([Stacks, Tag 0AU0]).

## Implementation notes

*The base.* `f^!` is constructed for morphisms of `FTS_S`, and only the compactification and the
underlying morphism of schemes enter the functor, not the base `S`. The functor of a shriekable
`f : X ⟶ Y` is taken over `S = Y`, and the comparison of `k = g ∘ f` over the target of `g`.

## References

* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0ATY](https://stacks.math.columbia.edu/tag/0ATY)
* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

/-- A separated finite-type morphism `p : X ⟶ S`, as an object of `FTS_S`. -/
abbrev ftsOf {X S : Scheme.{u}} (p : X ⟶ S) (hp : isSeparatedFiniteType p) : FTS S :=
  MorphismProperty.Over.mk ⊤ p hp

/-- A morphism of schemes over `S` between separated finite-type schemes over `S`, as a morphism
of `FTS_S`. -/
abbrev ftsHomOf {X Y S : Scheme.{u}} (f : X ⟶ Y) {p : X ⟶ S} {q : Y ⟶ S}
    (hp : isSeparatedFiniteType p) (hq : isSeparatedFiniteType q) (e : f ≫ q = p) :
    ftsOf p hp ⟶ ftsOf q hq :=
  MorphismProperty.Over.homMk f e trivial

/-- The identity is separated and of finite type. -/
theorem isSeparatedFiniteType_id (S : Scheme.{u}) : isSeparatedFiniteType (𝟙 S) :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

namespace UpperShriek

variable (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))

/-- The functor `f^!` of a shriekable `f : X ⟶ Y` at the compactification `c f`, over the base
`Y`. -/
abbrev shriekOf {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : IsShriekable f) :
    quasiCoherentDerivedCategoryPlusOfModel Y ⥤ quasiCoherentDerivedCategoryPlusOfModel X :=
  haveI := hf.target_noetherian
  upperShriekPlus (ftsHomOf f hf.separatedFiniteType (isSeparatedFiniteType_id Y)
    (Category.comp_id f)) (c f hf)

/-- The comparison `k^! ≅ f^! ∘ g^!` of [Stacks, Tag 0ATX] for `e : f ≫ g = k`, at the
compactifications `c f`, `c g`, `c k`, over the target of `g`. -/
def factorIsoOf {W X Y : Scheme.{u}} {f : W ⟶ X} {g : X ⟶ Y} {k : W ⟶ Y} (e : f ≫ g = k)
    (hf : IsShriekable f) (hg : IsShriekable g) (hk : IsShriekable k) :
    shriekOf c k hk ≅ shriekOf c g hg ⋙ shriekOf c f hf := by
  subst e
  haveI := hg.target_noetherian
  exact upperShriekCompIso
    (ftsHomOf f hk.separatedFiniteType hg.separatedFiniteType rfl)
    (ftsHomOf g hg.separatedFiniteType (isSeparatedFiniteType_id Y) (Category.comp_id g))
    (c f hf) (c g hg) (c (f ≫ g) hk)

/-- The comparisons `factorIsoOf` are associative: for `h ∘ g ∘ f`, the two composites
`k^! ⟶ f^! g^! h^!` through `(g ∘ h)^!` and through `(f ∘ g)^!` agree. -/
theorem factorIsoOf_assoc {W X Y Z : Scheme.{u}} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {fg : W ⟶ Y} {gh : X ⟶ Z} {k : W ⟶ Z} (efg : f ≫ g = fg) (egh : g ≫ h = gh)
    (ek : fg ≫ h = k) (ek' : f ≫ gh = k) (hf : IsShriekable f) (hg : IsShriekable g)
    (hh : IsShriekable h) (hfg : IsShriekable fg) (hgh : IsShriekable gh) (hk : IsShriekable k)
    (K : quasiCoherentDerivedCategoryPlusOfModel Z) :
    (factorIsoOf c ek' hf hgh hk).hom.app K ≫
        (shriekOf c f hf).map ((factorIsoOf c egh hg hh hgh).hom.app K) =
      (factorIsoOf c ek hfg hh hk).hom.app K ≫
        (factorIsoOf c efg hf hg hfg).hom.app ((shriekOf c h hh).obj K) := by
  subst efg egh ek
  have := hh.target_noetherian
  exact upperShriekFactorIso_assoc
    (f := ftsHomOf f hk.separatedFiniteType hgh.separatedFiniteType rfl)
    (g := ftsHomOf g hgh.separatedFiniteType hh.separatedFiniteType rfl)
    (h := ftsHomOf h hh.separatedFiniteType (isSeparatedFiniteType_id Z) (Category.comp_id h))
    rfl rfl rfl rfl (c f hf) (c g hg) (c h hh) (c (f ≫ g) hfg) (c (g ≫ h) hgh)
    (c ((f ≫ g) ≫ h) hk) K

/-- **The upper shriek formalism of a choice of compactifications.** For a compactification
`c f` of every separated finite-type `f` with Noetherian target, the functors `f^!` of
[Stacks, Tag 0A9Y] on `D⁺_QCoh`, the comparisons `k^! ≅ f^! ∘ g^!` of [Stacks, Tag 0ATX] and
their associativity of [Stacks, Tag 0ATY] (`DCAG.Duality.upperShriekFactorIso_assoc`). The unit
`(𝟙_X)^! ≅ 𝟭` and its two laws, the rest of [Stacks, Tag 0ATY], are
`DCAG.Duality.UpperShriek.unitIsoOf`, `DCAG.Duality.UpperShriek.factorIsoOf_id_comp` and
`DCAG.Duality.UpperShriek.factorIsoOf_comp_id`. -/
def ofCompactifications :
    UpperShriek fun X : Scheme.{u} => quasiCoherentDerivedCategoryPlusOfModel X where
  shriek f hf := shriekOf c f hf
  factorIso e hf hg hk := factorIsoOf c e hf hg hk
  factorIso_assoc efg egh ek ek' hf hg hh hfg hgh hk K :=
    factorIsoOf_assoc c efg egh ek ek' hf hg hh hfg hgh hk K

/-- **For a shriekable open immersion `j`, `j^!` is restriction** on `D⁺_QCoh`, at the
compactification `c j` ([Stacks, Tag 0AU0] together with [Stacks, Tag 0AA0]). -/
def shriekOfIsoOfIsOpenImmersion {X Y : Scheme.{u}} (j : X ⟶ Y) (hj : IsShriekable j)
    [IsOpenImmersion j] :
    shriekOf c j hj ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ OpenImmersion.restrictedDerivedRestrict j :=
  haveI := hj.target_noetherian
  haveI : IsOpenImmersion (ftsHomOf j hj.separatedFiniteType (isSeparatedFiniteType_id Y)
    (Category.comp_id j)).left := inferInstanceAs (IsOpenImmersion j)
  Functor.isoWhiskerRight (DominatingCompactification.upperShriekPlusIso
      (ftsHomOf j hj.separatedFiniteType (isSeparatedFiniteType_id Y) (Category.comp_id j))
      (c j hj) (openCompactification
        (ftsHomOf j hj.separatedFiniteType (isSeparatedFiniteType_id Y) (Category.comp_id j))))
      (ObjectProperty.ι _) ≪≫
    upperShriekPlusCompιIso
      (ftsHomOf j hj.separatedFiniteType (isSeparatedFiniteType_id Y) (Category.comp_id j))
      (openCompactification
        (ftsHomOf j hj.separatedFiniteType (isSeparatedFiniteType_id Y) (Category.comp_id j))) ≪≫
    Functor.isoWhiskerLeft (ObjectProperty.ι _) (upperShriekIsoRestrictOfOpenImmersion
      (ftsHomOf j hj.separatedFiniteType (isSeparatedFiniteType_id Y) (Category.comp_id j)))

end UpperShriek

end DCAG.Duality

end
