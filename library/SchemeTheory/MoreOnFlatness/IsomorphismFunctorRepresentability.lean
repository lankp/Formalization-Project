/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/IsomorphismFunctorRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnFlatness.Flattening.FreeRankLocus
public import SchemeTheory.MoreOnFlatness.Flattening.SubterminalFunctors
public import SchemeTheory.MoreOnFlatness.ModuleMapBaseChange
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre

/-!
# Representability of the isomorphism functor

Let $f : X → S$ be a morphism of schemes and let $u : F → G$ be a homomorphism of quasi-coherent
$\mathcal O_X$-modules. A monomorphism $Z → S$ represents the functor of the schemes $T$ over $S$
such that $u_T$ is an isomorphism if and only if those are the schemes whose structure morphism
factors through $Z$.

## Main definitions

* `DCAG.Flatness.ModuleMapBaseChangeSituation.IsoFactorizationCriterion`: the factorization property
* `DCAG.Flatness.ModuleMapBaseChangeSituation.representableByOfIsoFactorizationCriterion`: the
  representation it gives

## References

* [Stacks Project, Tag 05PF](https://stacks.math.columbia.edu/tag/05PF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

variable (D : ModuleMapBaseChangeSituation.{u})

/-- The base change of `u` to a scheme over `S` is an isomorphism if and only if the structure
morphism factors through `i`. -/
abbrev IsoFactorizationCriterion {Z : Scheme.{u}} (i : Z ⟶ D.S) : Prop :=
  ∀ T : Over D.S, D.IsIsomorphismAfterBaseChange T ↔ ∃ g : T.left ⟶ Z, g ≫ i = T.hom

/-- A monomorphism with the factorization property represents the isomorphism functor. -/
noncomputable def representableByOfIsoFactorizationCriterion {Z : Scheme.{u}} (i : Z ⟶ D.S)
    (hmono : Mono i) (hi : D.IsoFactorizationCriterion i) :
    D.isomorphismFunctor.RepresentableBy (Over.mk i) :=
  CategoryTheory.Over.representableByOfSubsingleton _ (Over.mk i) hmono fun T ↦
    (D.isomorphismFunctor_obj_nonempty_iff T).trans <| (hi T).trans
      ⟨fun ⟨g, hg⟩ ↦ ⟨Over.homMk g hg⟩, fun ⟨f⟩ ↦ ⟨f.left, Over.w f⟩⟩

end DCAG.Flatness.ModuleMapBaseChangeSituation
