/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EffectivityAlongRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Germs.PullbackCompatibility
public import SchemeTheory.Descent.Germs.PullbackFullyFaithful
public import SchemeTheory.TopologiesOnSchemes.Fpqc.DisjointUnion
public import SchemeTheory.Descent.LocalOnSourceTopologies.CanonicalDatum

/-!
# Effectivity of a descent datum from effectivity of its pullback to a refinement

Let `𝒰 = {U i ⟶ S}` be a family of morphisms of schemes with fixed target and let
`𝒱 = {V j ⟶ S}` refine it, that is, let `α` be a morphism of families over the identity of `S`
going from `𝒱` to `𝒰`. Pulling descent data back along `α` is a functor from the descent data
relative to `𝒰` to the descent data relative to `𝒱`. When that functor is fully faithful and
carries the canonical descent datum of a scheme over `S` to the canonical descent datum of the
same scheme, it reflects effectivity: a descent datum relative to `𝒰` whose pullback to `𝒱` is
effective is itself effective.

## Main results

* `CategoryTheory.Functor.essImage_of_essImage_comp_obj`: a fully faithful functor reflects
  essential images.

## References

* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02VZ](https://stacks.math.columbia.edu/tag/02VZ)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- A fully faithful functor reflects essential images: if `G` is fully faithful and `G.obj Y`
lies in the essential image of `F ⋙ G`, then `Y` lies in the essential image of `F`. -/
theorem essImage_of_essImage_comp_obj (F : C ⥤ D) (G : D ⥤ E) [G.Full] [G.Faithful] {Y : D}
    (h : (F ⋙ G).essImage (G.obj Y)) : F.essImage Y := by
  obtain ⟨A, ⟨e⟩⟩ := h
  exact ⟨A, ⟨G.preimageIso e⟩⟩

end CategoryTheory.Functor

namespace AlgebraicGeometry

open CategoryTheory

variable {S : Scheme.{u}} {U V : PreZeroHypercover.{u} S}

/-- A refinement of the family `V` by the family `U`, read as a morphism of families of
morphisms of schemes with fixed target over the identity of the common target. -/
abbrev MorphismOfSchemeFamilies.ofRefinement (α : U.HomOver V (𝟙 S)) :
    MorphismOfSchemeFamilies.{u} where
  sourceBase := S
  targetBase := S
  sourceFamily := U
  targetFamily := V
  baseHom := 𝟙 S
  familyHom := α

end AlgebraicGeometry

end

end
