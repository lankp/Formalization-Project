/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/ImmersionLocalRepresentatives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Cover.Sigma
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.LocalOnSourceTopologies.AffineCriteria
public import SchemeTheory.MoreOnMorphisms.Descent.SeparatedQuasiFiniteSchemeDescent

/-!
# Gluing local representatives by immersions

Let `P` be a property of schemes over a base `B` which is stable under pulling back along
morphisms over `B` and which descends along the base changes of a fixed fppf covering family
`{q i : U i ⟶ B}`. If over each `U i` the property is represented by an immersion
`W i ⟶ U i` — a scheme over `U i` has the property, viewed over `B`, exactly when it factors
through `W i` — then the property is represented by an immersion `Z ⟶ B`.

This is the descent step shared by the representability theorems of the flatness chapter. The
local representatives carry a descent datum whose comparison isomorphisms are forced by
subterminality, the datum is effective because an immersion is separated and locally
quasi-finite (Stacks 02W8), the glued morphism is an immersion because being one is fppf local
on the base (Stacks 02YM), and it represents `P` because both `P` and the functor of points of
the glued scheme are sheaves for the covering, the latter by subcanonicality of the fpqc
topology. In the language of Stacks 02W5 this is the equivalence between sheaves which are
representable over every member of a covering and descent data of schemes, read off at
subterminal sheaves.

## Main results

* `DCAG.Flatness.exists_immersion_of_openCover`: the same along an open cover of `B`, for a
  property of morphisms into `B`, with local representatives given as immersions into `B`
  whose image lies in the member of the cover.

## References

* [Stacks Project, Tag 02W5](https://stacks.math.columbia.edu/tag/02W5)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 02YM](https://stacks.math.columbia.edu/tag/02YM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness

/-- Morphisms over the base into an object whose structure morphism is a monomorphism form a
subsingleton. -/
theorem subsingleton_overHom_of_mono {S : Scheme.{u}} (T W : Over S) [Mono W.hom] :
    Subsingleton (T ⟶ W) :=
  ⟨fun a b ↦ Over.OverMorphism.ext ((cancel_mono W.hom).mp ((Over.w a).trans (Over.w b).symm))⟩

/-- The structure map of a local representative is a monomorphism when the representative's own
structure morphism is. -/
theorem mono_structureMap {S U' : Scheme.{u}} (q' : U' ⟶ S) (W' : Over U')
    [Mono W'.hom] : Mono (AlgebraicGeometry.structureMap q' W') :=
  (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono W'.hom))

section Family

variable {B : Scheme.{u}} (P : Over B → Prop) (hP : ∀ {T T' : Over B}, (T' ⟶ T) → P T → P T')
  {I : Type u} {U : I → Scheme.{u}} (q : ∀ i, U i ⟶ B) (W : ∀ i, Over (U i))

attribute [local instance] mono_structureMap

/-- A subterminal sheaf is inhabited over an object exactly when it is inhabited over every
member of a covering family. -/
theorem nonempty_iff_forall_of_subsingleton_sheaf {C : Type*} [Category C]
    {J : GrothendieckTopology C} (F : Cᵒᵖ ⥤ Type*) (hF : Presieve.IsSheaf J F)
    (hsub : ∀ T, Subsingleton (F.obj (op T))) {T : C} {I' : Type*} (U' : I' → C)
    (f' : ∀ i, U' i ⟶ T) (hf : Sieve.ofArrows U' f' ∈ J T) :
    Nonempty (F.obj (op T)) ↔ ∀ i, Nonempty (F.obj (op (U' i))) := by
  classical
  refine ⟨fun ⟨s⟩ i ↦ ⟨F.map (f' i).op s⟩, fun hs ↦ ?_⟩
  have hc : Presieve.Arrows.Compatible F f' fun i ↦ Classical.choice (hs i) :=
    fun i j V' a b _ ↦ @Subsingleton.elim _ (hsub V') _ _
  have hsheaf := (Presieve.isSheafFor_iff_generate (Presieve.ofArrows U' f')).mpr (hF _ hf)
  obtain ⟨s, _, _⟩ := (Presieve.isSheafFor_arrows_iff (π := f') (P := F)).mp hsheaf _ hc
  exact ⟨s⟩

/-- The projection from the base change of a scheme over the base along a member of the family. -/
noncomputable abbrev overBaseChangeProjection {S U' : Scheme.{u}} (q' : U' ⟶ S)
    (T : Over S) : (Over.map q').obj ((Over.pullback q').obj T) ⟶ T :=
  Over.homMk (pullback.fst T.hom q') pullback.condition

/-- Base changing a covering family of the base along a scheme over it covers that scheme. -/
theorem overBaseChangeProjection_covering {S : Scheme.{u}} {I' : Type u}
    {U' : I' → Scheme.{u}} (q' : ∀ i, U' i ⟶ S)
    (hq : Presieve.ofArrows U' q' ∈ Scheme.fpqcPrecoverage S) (T : Over S) :
    Sieve.ofArrows (fun i ↦ (Over.map (q' i)).obj ((Over.pullback (q' i)).obj T))
      (fun i ↦ overBaseChangeProjection (q' i) T) ∈ (Scheme.fpqcTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck
    (({ I₀ := I', X := U', f := q', mem₀ := hq } :
      Scheme.fpqcPrecoverage.ZeroHypercover S).pullback₁ T.hom).mem₀

end Family

end DCAG.Flatness

end
