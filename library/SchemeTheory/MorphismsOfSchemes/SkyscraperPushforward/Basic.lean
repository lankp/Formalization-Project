/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SkyscraperPushforward/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Skyscraper
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pushforward of a skyscraper sheaf, and the inverse-image stalk as a functor

For a continuous `f : X ⟶ Y` and `x : X`, the direct image of the skyscraper sheaf at `x` is the
skyscraper sheaf at `f x`, and the stalk at `x` of the sheaf inverse image is naturally isomorphic,
as a functor of the sheaf, to the stalk at `f x`.

## Main definitions

* `DCAG.SkyscraperPushforward.skyscraperSheafPushforwardIso`:
  `skyscraperSheafFunctor x ⋙ TopCat.Sheaf.pushforward C f ≅ skyscraperSheafFunctor (f x)`.
* `DCAG.SkyscraperPushforward.stalkSheafPullbackMateNatIso`: a natural isomorphism between the
  same two functors, the conjugate of the skyscraper comparison under the composite of the
  inverse-image/direct-image adjunction with the stalk/skyscraper adjunction.

## Implementation notes

`DCAG.SheafifyStalk.stalkSheafPullbackIso` is a composite of three natural comparisons, but its
naturality cannot be obtained by reassociating their naturality squares: that needs
`TopCat.Sheaf.pullback` identified with the sheafification of the presheaf inverse image through
`TopCat.Sheaf.pullbackIso`, a genuine isomorphism between chosen left adjoints, so the reassociated
equation is not type-correct at the transparency `rw` and `simp` use to build a motive. The three
are instead composed as natural isomorphisms of functors, where `Functor.isoWhiskerLeft` and
`Functor.isoWhiskerRight` need no associator.

Decidability for `skyscraperSheafFunctor` is supplied by the local instance
`Classical.propDecidable`, so that both sides of the skyscraper comparison use the same term and
`Iso.refl` type-checks; `stalkSkyscraperSheafAdjunction` needs it too.

`TopCat.Presheaf.stalk` is made implicitly reducible for `stalkPullbackHom_homEquiv_symm`, whose
first rewrite otherwise fails to match `F.stalk x` with `(stalkFunctor C x).obj F`.

The value category's hom universe equals the universe of the underlying space, as
`TopCat.Presheaf.stalkFunctor` and `TopCat.Sheaf.pullback` both require.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe v u

noncomputable section

namespace DCAG.SkyscraperPushforward

section Skyscraper

attribute [local instance] Classical.propDecidable

variable {C : Type u} [Category.{v} C] [HasTerminal C] {X Y : TopCat.{v}}

/-- The direct image of a skyscraper sheaf is the skyscraper sheaf at the image point:
`skyscraperSheafFunctor x ⋙ f_* ≅ skyscraperSheafFunctor (f x)`. -/
@[ega "IV 21.9.1" "more general"]
public def skyscraperSheafPushforwardIso (f : X ⟶ Y) (x : X) :
    skyscraperSheafFunctor x ⋙ TopCat.Sheaf.pushforward C f ≅ skyscraperSheafFunctor (f x) :=
  Iso.refl _

end Skyscraper

section StalkPullback

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
variable [∀ P Q, FunLike (FA P Q) (CA P) (CA Q)] [ConcreteCategory.{v} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y : TopCat.{v}}

section Mates

attribute [local instance] Classical.propDecidable

/-- The isomorphism `(stalk at f x) ≅ f⁻¹ ⋙ (stalk at x)` on sheaves on `Y` conjugate to
`DCAG.SkyscraperPushforward.skyscraperSheafPushforwardIso` under the adjunctions
`f⁻¹ ⋙ (stalk at x) ⊣ skyscraperSheafFunctor x ⋙ f_*` and
`(stalk at f x) ⊣ skyscraperSheafFunctor (f x)`. -/
public def stalkSheafPullbackMateNatIso (f : X ⟶ Y) (x : X) :
    TopCat.Sheaf.forget A Y ⋙ TopCat.Presheaf.stalkFunctor A (f x) ≅
      TopCat.Sheaf.pullback A f ⋙ TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A x :=
  (conjugateIsoEquiv ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).comp
    (stalkSkyscraperSheafAdjunction x)) (stalkSkyscraperSheafAdjunction (f x))).symm
      (skyscraperSheafPushforwardIso f x)

end Mates

end StalkPullback

end DCAG.SkyscraperPushforward

end

end
