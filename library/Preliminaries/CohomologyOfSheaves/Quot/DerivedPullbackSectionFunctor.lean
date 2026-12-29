/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/DerivedPullbackSectionFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.BottomRankStratum
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects

/-!
# The sections of a derived pullback on the test schemes over an algebraic space

Let `S` be a scheme, let `B` be an algebraic space over `S` and let `K` be a pseudo-coherent
object of `D(𝒪_B)`.  Stacks 08JX studies two functors on the test schemes over `B`,

> `(g : T → B) ↦ H⁰(T, H⁰(Lg^*K))`  and  `(g : T → B) ↦ H⁰(T, Lg^*K)`,

and asserts, under a vanishing hypothesis on the cohomology of the derived pullbacks, that each
is an algebraic space affine and of finite presentation over `B` — and, for the second, that `K`
is moreover perfect and locally of Tor amplitude in `[0, b]`.

This file constructs the **second** functor, together with its projection to `B`, and states both
vanishing hypotheses and the conclusions.  Nothing in the chapter constructed either functor
before.

## Main definitions

* `CategoryTheory.PullbackData`: **a pullback pseudofunctor datum**, and
  `CategoryTheory.PullbackData.IsCoherent` its coherence.  This is the abstract shape of the
  pseudofunctoriality of an inverse image, recorded so that the relative Hom construction is
  carried out once and for all.
* `AlgebraicGeometry.Space.derivedPull`: `Lf^*` for a morphism of algebraic spaces, with the
  existence premise discharged from a hypothesis rather than carried as an instance argument.
* `AlgebraicGeometry.Space.derivedPullbackSectionFunctor`: **the functor of Stacks 08JX,
  part (2)**, `(g : T → B) ↦ H⁰(T, Lg^*K)`.
* `AlgebraicGeometry.Space.degreeZeroPullbackSections`: **the value of the functor of Stacks
  08JX, part (1)**, the group `H⁰(T, H⁰(Lg^*K))`.
* `AlgebraicGeometry.Space.HasVanishingDegreeNegOneDerivedPullback` and
  `AlgebraicGeometry.Space.HasVanishingNegativeDerivedPullback`: the hypotheses of the two parts.

## Main results

* `AlgebraicGeometry.Space.derivedPullbackSectionFunctor_obj_equiv`: the value of the functor of
  part (2) at a test scheme is `Hom_{D(𝒪_T)}(𝒪_T, Lg^*K)`, the degree-zero hypercohomology of
  `Lg^*K`.
* `AlgebraicGeometry.Space.derivedPullbackSectionFunctorToBase`: **the projection to `B`** of the
  functor of part (2).
* `AlgebraicGeometry.Space.degreeZeroPullbackSections_equiv`: the value of the functor of
  part (1) read as `Hom_{𝒪_T}(𝒪_T, H⁰(Lg^*K))`.

## Where the conclusions of the tag are proved

The conclusions of both parts are named here and proved elsewhere in the chapter:
`isAffineFinitePresentationSectionFunctor_of_hasVanishingNegativeDerivedPullback`
(`StacksFrontier/AlgebraicGeometry/Quot/DerivedSectionsFunctor.lean`) is part (2) for the functor
built here, `isAffineFinitePresentationAlgebraicSpaceOver_degreeZeroSectionsFunctor`
(`StacksFrontier/AlgebraicGeometry/Quot/DegreeZeroSectionsRepresentable.lean`) is part (1), and
`isPerfect_and_locally_hasTorAmplitude_of_hasVanishingNegativeDerivedPullback`
(`StacksFrontier/AlgebraicGeometry/Quot/PerfectOfVanishingPullbacks.lean`) is the perfectness of
`K` together with its local Tor amplitude in `[0, b]`.

**The functor of part (1).**  Only its values are constructed here, not its restriction maps.
The degree-zero cohomology of a derived pullback is not the pullback of the degree-zero
cohomology — that identification is precisely the base-change comparison recorded as
`AlgebraicGeometry.Space.BottomRankStratum.BottomRankBaseChange` — so the restriction map along a
morphism of test schemes would need a comparison `g^*H⁰(E) ⟶ H⁰(Lg^*E)`, for which this
development has no declaration.  Part (1) is proved instead on the degree-zero sections functor
of a K-flat complex representing `K`, which takes these values by
`AlgebraicGeometry.Space.degreeZeroSectionsEquiv`.  The functor of part (2) needs no such
comparison, which is the reason it and not the functor of part (1) is the one built here:
degree-zero hypercohomology is a Hom *in the derived category*, so derived inverse image of
morphisms is all its functoriality needs.

## Implementation notes

**Why the pseudofunctoriality is data.**  The composition comparison `L(f ≫ g)^* ≅ Lg^* ∘ Lf^*`
of Stacks 0D6D is taken as data rather than built in place, so that a consumer may supply its own
inverse images, exactly as `AlgebraicGeometry.Space.ModulePushforwardCoherence` does for the
pseudofunctoriality of Stacks 03LU of the *underived* inverse image, and as the relative Hom
functor of Stacks 08JT consumes it in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Quot/RelativeHom.lean`.  For the derived
pullback of
`𝒪`-modules on algebraic spaces the datum is built with no hypothesis by
`AlgebraicGeometry.Space.derivedPullbackCoherence`
(`PropertiesOfAlgebraicSpaces/Quot/SmallEtaleDerivedPullbackCoherence.lean`), its composition
comparison coming from the ringed-topos Stacks 0D6D of
`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/CompositionOnRingedTopoi.lean`.

**Why the calculus is generic.**  The triangle calculus and the two functor laws are proved for
an abstract `CategoryTheory.PullbackData` rather than for the derived pullback, because the
derived categories of modules on algebraic spaces are expensive to compare: at the abstract level
the two laws are `CategoryTheory.Functor.conjHom_id` and
`CategoryTheory.Functor.conjHom_comp` applied to a coherence equation, and the instantiation is a
syntactic match.  The same two generic lemmas are what
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Quot/RelativeHom.lean` uses for Stacks
08JT.

**The existence premise.**  `AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` carries
`CategoryTheory.Functor.HasLeftDerivedFunctor` as an instance argument.  It is threaded through
this file as `AlgebraicGeometry.Space.BottomRankStratum.HasDerivedModulePullbacks`, as it is in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/Perfect/BottomRankStratum.lean`,
and the theorem
`AlgebraicGeometry.Space.hasDerivedModulePullbacks`
(`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Quot/DerivedPullbackPseudofunctor.lean`)
discharges it for every
morphism of algebraic spaces.

**The value universe.**  The sections of a sheaf of `𝒪`-modules on the small étale site of an
algebraic space, and the Hom sets of `D(𝒪)`, both live in `Type (u + 1)`, which is the value
universe of `AlgebraicGeometry.Space.IsAffineFinitePresentationAlgebraicSpaceOver`; so the
conclusion predicate applies to both functors with no further universe lift.

## References

* [Stacks Project, Tag 08JX](https://stacks.math.columbia.edu/tag/08JX)
* [Stacks Project, Tag 08JT](https://stacks.math.columbia.edu/tag/08JT)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08G8](https://stacks.math.columbia.edu/tag/08G8)
* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] {D : A → Type u₂} [∀ a, Category.{v₂} (D a)]

/-- **A pullback pseudofunctor datum on `A` with fibres `D`**: a contravariant assignment of a
functor `D b ⥤ D a` to each morphism `a ⟶ b`, together with the comparison of the inverse image
along an identity with the identity functor and the comparison of the inverse image along a
composite with the composite of the inverse images. -/
structure PullbackData (A : Type u₁) [Category.{v₁} A] (D : A → Type u₂)
    [∀ a, Category.{v₂} (D a)] where
  /-- The inverse image along a morphism of `A`. -/
  pull : ∀ {a b : A}, (a ⟶ b) → (D b ⥤ D a)
  /-- The inverse image along an identity is the identity functor. -/
  idIso : ∀ a : A, pull (𝟙 a) ≅ 𝟭 (D a)
  /-- The inverse image along a composite is the composite of the inverse images. -/
  compIso : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c), pull (f ≫ g) ≅ pull g ⋙ pull f

namespace PullbackData

variable (P : PullbackData A D)

/-- The inverse image along a morphism `k` presented as a composite `f ≫ g = k`, compared with
the composite of the inverse images along `g` and along `f`.

Taking the composite as a hypothesis rather than writing `f ≫ g` is what lets a consumer indexed
by a category of test objects use the comparison at a morphism that *equals* a composite without
first rewriting. -/
def triangle {a b c : A} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (hk : f ≫ g = k) :
    P.pull k ≅ P.pull g ⋙ P.pull f :=
  eqToIso (congrArg (fun m : a ⟶ c => P.pull m) hk.symm) ≪≫ P.compIso f g

/-- `CategoryTheory.PullbackData.triangle` written out. -/
theorem triangle_eq {a b c : A} {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (hk : f ≫ g = k) :
    P.triangle hk =
      eqToIso (congrArg (fun m : a ⟶ c => P.pull m) hk.symm) ≪≫ P.compIso f g :=
  rfl

/-- At the composite itself the comparison is the composition comparison. -/
theorem triangle_rfl {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    P.triangle (f := f) (g := g) rfl = P.compIso f g := by
  rw [triangle_eq]
  simp

/-- **Coherence of a pullback pseudofunctor datum**: the unit law, in the form that identifies
the comparison for a composite whose first factor is an identity, and the associativity law for
three composable morphisms. -/
structure IsCoherent (P : PullbackData A D) : Prop where
  /-- The comparison for `𝟙 a ≫ g` is the unit law. -/
  triangle_id : ∀ {a b : A} (g : a ⟶ b) (hk : 𝟙 a ≫ g = g),
    P.triangle hk = (Functor.rightUnitor (P.pull g)).symm ≪≫
      Functor.isoWhiskerLeft (P.pull g) (P.idIso a).symm
  /-- Breaking the inverse image along a triple composite into three steps through either of the
  two intermediate composites gives the same comparison. -/
  triangle_comp : ∀ {a b c d : A} {f : a ⟶ b} {g : b ⟶ c} {p : c ⟶ d}
      {k : a ⟶ c} {q : b ⟶ d} {r : a ⟶ d}
      (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r),
    P.triangle hkr ≪≫ Functor.isoWhiskerLeft (P.pull p) (P.triangle hk) =
      P.triangle hr ≪≫ Functor.isoWhiskerRight (P.triangle hq) (P.pull f) ≪≫
        Functor.associator (P.pull p) (P.pull g) (P.pull f)

namespace IsCoherent

variable {P}

/-- The associativity law, solved for the comparison along the triple composite.  This is the
shape `CategoryTheory.Functor.conjHom_comp` consumes. -/
theorem triangle_comp' (hP : P.IsCoherent) {a b c d : A} {f : a ⟶ b} {g : b ⟶ c} {p : c ⟶ d}
    {k : a ⟶ c} {q : b ⟶ d} {r : a ⟶ d}
    (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r) :
    P.triangle hkr =
      (P.triangle hr ≪≫ Functor.isoWhiskerRight (P.triangle hq) (P.pull f) ≪≫
          Functor.associator (P.pull p) (P.pull g) (P.pull f)) ≪≫
        (Functor.isoWhiskerLeft (P.pull p) (P.triangle hk)).symm := by
  rw [← hP.triangle_comp hk hq hr hkr, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end IsCoherent

end PullbackData

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The derived pullback as a pullback pseudofunctor datum -/

/-- The derived category of `𝒪`-modules on an algebraic space, as a family indexed by the
algebraic spaces over `S`. -/
abbrev derivedModules (X : AlgebraicSpaces B S hS) :=
  DerivedCategory (Modules.{u, u} B S hS X.1 X.2)

/-- **The derived pullback `Lf^*` along a morphism of algebraic spaces**, with the existence
premise of `AlgebraicGeometry.Space.BottomRankStratum.HasDerivedModulePullbacks` discharged from
`hL` rather than carried as an instance argument.

This is `AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`, Tag 06YY for the morphism of
small étale ringed topoi of Stacks 03G8. -/
abbrev derivedPull (hL : BottomRankStratum.HasDerivedModulePullbacks B S hS)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    derivedModules B S hS Y ⥤ derivedModules B S hS X :=
  haveI := hL f
  smallEtaleDerivedModulePullback B S hS f

end AlgebraicGeometry.Space

end
