/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RelativelyPerfectHomDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback

/-!
# Descent of derived homomorphisms in a relative descent situation of algebraic spaces

In a relative descent situation — a directed inverse system of quasi-compact quasi-separated
algebraic spaces with affine transitions, a flat finitely presented space `X₀` over one stage
`Y₀`, and its base changes `Xᵢ` and `X` — an object of `D(𝒪_{X₀})` pulls back to every `Xᵢ` and
to `X`. For `Kᵢ = Lf_{i0}^*K₀` and `Lᵢ = Lf_{i0}^*L₀` the derived homomorphism sets
`Hom_{D(𝒪_{Xᵢ})}(Kᵢ, Lᵢ)` form a system over the stages, with a canonical map from its colimit
to `Hom_{D(𝒪_X)}(K, L)`. This file constructs that system and its colimit comparison, and the
restriction of the situation along a flat finitely presented morphism onto `X₀`.

## Main definitions

* `AlgebraicGeometry.Space.DerivedPullbackComposition`: the pseudofunctoriality of the derived
  pullback on the small étale ringed topoi of algebraic spaces, as a datum.
* `AlgebraicGeometry.Space.RelativeDescentSituation.restrict`: the situation restricted along a
  flat morphism of finite presentation `g : U₀ ⟶ X₀`: the inverse system and its limit are
  unchanged, `U₀` replaces `X₀` with structure morphism `g ≫ p₀`, and the base changes are the
  fibre products `Xᵢ ×_{X₀} U₀` and `X ×_{X₀} U₀`.
* `AlgebraicGeometry.Space.RelativeDescentSituation.homFunctor` and `homCocone`: the system of
  derived homomorphism sets over the stages and the cocone on it with vertex
  `Hom_{D(𝒪_X)}(K, L)`.
* `AlgebraicGeometry.Space.RelativeDescentSituation.HomDescent`: every homomorphism at the limit
  comes from a stage, and two homomorphisms at a stage with the same image agree at a later
  stage.

## Main results

* `AlgebraicGeometry.Space.RelativeDescentSituation.homDescent_iff_nonempty_isColimit` and
  `homDescent_iff_isIso_colimitDesc`: `HomDescent` says exactly that the cocone is colimiting,
  equivalently that the canonical map out of the colimit is an isomorphism.

## References

* [Stacks Project, Tag 0DKV](https://stacks.math.columbia.edu/tag/0DKV)
* [Stacks Project, Tag 0DKU](https://stacks.math.columbia.edu/tag/0DKU)
* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08H9](https://stacks.math.columbia.edu/tag/08H9)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u v

attribute [local instance 10000] HasDerivedCategory.standard

section Composition

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  [∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y),
    (smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y)]

/-- The pseudofunctoriality of the derived pullback of modules on the small étale ringed topoi of
algebraic spaces: the identification `Lg^* ⋙ Lf^* ≅ L(f ∘ g)^*` attached to a factorisation, the
identification `L(𝟙)^* ≅ 𝟭`, and their associativity and unit coherences. -/
structure DerivedPullbackComposition where
  /-- The identification `Lg^* ⋙ Lf^* ≅ Lk^*` attached to a factorisation `f ≫ g = k`. -/
  iso : ∀ {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z), f ≫ g = k →
    (smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f ≅
      smallEtaleDerivedModulePullback B S hS k)
  /-- The identification `L(𝟙)^* ≅ 𝟭`. -/
  idIso : ∀ X : AlgebraicSpaces B S hS,
    smallEtaleDerivedModulePullback B S hS (𝟙 X) ≅ 𝟭 _
  /-- The identifications of the factorisations of a threefold composite agree. -/
  iso_assoc : ∀ {V W Y Z : AlgebraicSpaces B S hS} (p : V ⟶ W) (t : W ⟶ Y) (a : Y ⟶ Z)
    (b : W ⟶ Z) (q : V ⟶ Y) (c : V ⟶ Z) (hb : t ≫ a = b) (hq : p ≫ t = q) (hc : q ≫ a = c)
    (hpb : p ≫ b = c) (M : DerivedCategory
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))),
    (iso p t q hq).app ((smallEtaleDerivedModulePullback B S hS a).obj M) ≪≫
        (iso q a c hc).app M =
      (smallEtaleDerivedModulePullback B S hS p).mapIso ((iso t a b hb).app M) ≪≫
        (iso p b c hpb).app M
  /-- The identification of a factorisation through an identity is the one `idIso` gives. -/
  iso_id : ∀ {X Z : AlgebraicSpaces B S hS} (a : X ⟶ Z) (h : 𝟙 X ≫ a = a),
    iso (𝟙 X) a a h =
      Functor.isoWhiskerLeft (smallEtaleDerivedModulePullback B S hS a) (idIso X) ≪≫
        (smallEtaleDerivedModulePullback B S hS a).rightUnitor

end Composition

end AlgebraicGeometry.Space

end
