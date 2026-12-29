/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SemiRepresentable/PushPullNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproducts
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.Tactic.CategoryTheory.Slice
public import Mathlib.Algebra.Category.Grp.Basic
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Stacks 0D86 is natural in the semi-representable object

For a semi-representable object `K` of a site `(C, J)`, Stacks 0D86 identifies the product of
the push-pull functors of the components of `K` with the internal hom out of the sheafification
`F(K)^#`,

`∏ i, j_{K_i,*} j_{K_i}^{-1} ≅ SheafHom(F(K)^#, -)`,

naturally in the sheaf. This file proves that the identification is also natural in `K`: a
morphism `f : K ⟶ L` of semi-representable objects induces a restriction map on the left and
`SheafHom(F(f)^#, -)` on the right, and the square commutes.

The file also identifies the left-hand side above with a single push-pull. The componentwise
localization functor `j_K : C/K ⥤ C` is continuous and cocontinuous, so it has a morphism of
topoi whose push-pull `j_{K,*} j_K^{-1}` is a functor on sheaves on `(C, J)`; under the product
description of sheaves on `C/K` it is the product of the push-pulls of the components, hence by
Stacks 0D86 it is `SheafHom(F(K)^#, -)`.

## Implementation notes

This is an input of the *source's* fork proof of the fullness clause of Stacks 0D8E: the fork
exhibiting `a_* a^{-1} G` as an equalizer has its two legs indexed by the two face maps
`K_1 ⟶ K_0`, and without naturality in the semi-representable object those face maps cannot be
carried across the Stacks 0D86 isomorphism. For a hypercovering of the final presheaf that
clause is proved from local fullness of `j_total` instead, in
`StacksFrontier/CategoryTheory/Sites/Simplicial/HypercoveringUnit.lean`; what the fork route is
still wanted for is the hypercovering-of-an-object setting of Stacks 0D8K, where that input is
not available and the gap is recorded in
`StacksFrontier/CategoryTheory/Sites/Simplicial/HypercoveringObjectDescent.lean`.

Every map here is a mate: `pushPullContraMap` is the conjugate of `h_g^# × -`, and the proof of
the naturality square is the corresponding `CategoryTheory.conjugateEquiv` calculus, reduced to
two computations — that the internal-hom transition is the mate of the coproduct transition
(`piSheafHomMap_eq_conjugateEquiv`), and that the coproduct transition corresponds to
`F(f)^# × -` (`coproductProdFunctorMap_comp_coproductProdFunctorIso`).

Proofs here must `show` the fully unfolded `∏ᶜ` or `∐` form before applying
`CategoryTheory.Limits.Pi.hom_ext` or `.Sigma.hom_ext`: `Pi.functor` and `Sigma.functor` are
semireducible, so `rw` and `simp` otherwise refuse to fire on a goal mixing
`(productPushPullFunctor J K).obj X` with `∏ᶜ (fun i ↦ …)`. This is the discipline
`StacksFrontier/CategoryTheory/Sites/SemiRepresentable/PushPull.lean` itself uses.

`pushPullProductIso` takes the topology of `C/K` as a parameter together with a proof that it is
the componentwise localized topology, rather than using that topology directly. The reason is
the intended consumer: the component site of a simplicial semi-representable object carries its
topology as the topology generated by a family of coverings, which is only *propositionally* the
componentwise localized one, so a statement about the latter would not apply to it without a
transport of the whole isomorphism. With the topology as a parameter the transport is the single
`subst` at the head of the proof.

Three `example`s record the definitional identifications the construction of
`pushPullProductIso` relies on: that restriction along `j_K` followed by the product description
of sheaves on `C/K` *is* the family of componentwise restrictions, that the functor of
`formalCoproductSliceSheavesEquivalence` *is* `restrictSheaf`, and that the composite of the
componentwise restrictions with the product of the componentwise pushforwards *is*
`productPushPullFunctor`. None of the three is provable by `simp`, and each is silently relied on,
so a change to any of the definitions involved should fail here rather than inside the proof.

## References

* [Stacks Project, Tag 0D86](https://stacks.math.columbia.edu/tag/0D86)
* [Stacks Project, Tag 0D85](https://stacks.math.columbia.edu/tag/0D85)
* [Stacks Project, Tag 0D7X](https://stacks.math.columbia.edu/tag/0D7X)
* [Stacks Project, Tag 0D8E](https://stacks.math.columbia.edu/tag/0D8E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.OverShriek

universe u₁ u₂ v₁ v₂ u

namespace DCAG.CategoryTheory

open CategoryTheory

/-- A transformation of right adjoints whose adjunct is the obvious one is the conjugate. -/
theorem eq_conjugateEquiv {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
    {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (t : R₁ ⟶ R₂)
    (h : ∀ d, L₂.map (t.app d) ≫ adj₂.counit.app d = α.app (R₁.obj d) ≫ adj₁.counit.app d) :
    t = conjugateEquiv adj₁ adj₂ α := by
  ext d
  refine (adj₂.homEquiv (R₁.obj d) d).symm.injective ?_
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h d,
    conjugateEquiv_counit adj₁ adj₂ α d]

end DCAG.CategoryTheory

end
