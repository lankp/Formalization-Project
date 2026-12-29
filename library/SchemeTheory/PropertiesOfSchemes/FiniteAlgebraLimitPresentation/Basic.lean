/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteAlgebraLimitPresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.Order.ULift
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.AlgebraPullbackQcoh.BaseChangeIso
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.FiniteLimitPresentation
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# Finite algebra sheaves as directed colimits, from a limit presentation of the relative spectrum

Let `X` be a quasi-compact and quasi-separated scheme and let `A` be a finite quasi-coherent
sheaf of `𝒪_X`-algebras.  Under the anti-equivalence of [Stacks, Tag 01SA] the algebra `A` is
`Y_* 𝒪_Y` for a scheme `Y` finite over `X`, and [Stacks, Tag 09YY] presents such a `Y` as the
inverse limit of a directed system of schemes finite and of finite presentation over `X` with
closed-immersion transition maps.  Transporting that limit through the anti-equivalence turns it
into a directed colimit presentation of `A` by finite, finitely presented quasi-coherent
algebras with surjective transition maps, which is the assertion of [Stacks, Tag 086N].

This file proves that transport, and then constructs the limit presentation it consumes, so
that Tag 086N holds outright.  The transport is stated against the explicit hypothesis
`FiniteLimitPresentation`, transcribed from the statement of Tag 09YY, and discharges
everything in Tag 086N *other than* Tag 09YY: the whole passage from schemes to algebra
sheaves.  Tag 09YY is then proved in `finiteLimitPresentationOfIsFinite`: a finite morphism is
locally of finite type, so [Stacks, Tag 09ZQ] presents it as an inverse limit of morphisms of
finite presentation with closed-immersion transition maps, and [Stacks, Tag 09ZN] makes those
stages finite over the base from some index onwards, so restricting the system to that cofinal
tail — a restriction along an initial functor, which preserves the limit — gives a presentation
all of whose stages are finite.

Tag `086N` is carried by `exists_isColimit_finite_finitePresentation`, the unconditional
statement; `exists_isColimit_finite_finitePresentation_of_finiteLimitPresentation` is the
same conclusion with the limit presentation as an explicit hypothesis.

## Main definitions

* `FiniteLimitPresentation f` records a directed inverse system of schemes over the base
  together with a limiting cone from the source, with every stage finite and of finite
  presentation over the base and every transition map a closed immersion.  This is the data of
  [Stacks, Tag 09YY].

## Main results

* `isColimit_of_isLimit_affineOver` transports a limit cone of schemes affine over `X`, over a
  connected index category, to a colimit cocone of quasi-coherent algebras.  This is the
  mathematical core: the comparison is checked on the sections over each affine open, where the
  limit of affines is computed by global sections, and a morphism of sheaves is determined by
  its restriction to the affine opens.

## Implementation notes

The restriction functor `restrictOver U : Over X ⥤ Scheme` sending `Y` to the open subscheme
`Y.hom ⁻¹ᵁ U` is shown isomorphic to pulling back along `U.ι` and forgetting, which is how it
inherits preservation of connected limits; this is what lets the sections over an affine open
`U` be computed as a colimit.

`DCAG.AffineAlgebraEquivalence.pushforwardAlgebra` and the finiteness predicates of
`DCAG.RelativeSpec.AlgebraSheaf` realize the pushforward algebra of Tag 01SA and the finiteness
and finite presentation
predicates on sheaves of algebras of Tag 05JS used in the tagged statement.

`FiniteLimitPresentation.indexType` is declared in `Type (u + 1)`, in faithfulness to Tag 09YY,
whereas [Stacks, Tag 09ZQ] supplies its index in `Type u`; the cofinal tail is therefore
transported along `ULift` when the presentation is assembled.  Keeping the index small up to
that point is what lets [Stacks, Tag 09ZN] be applied in the form whose index type and scheme
type share a universe, which is the form the repository proves with no smallness hypothesis.

## References

* [Stacks Project, Tag 086N](https://stacks.math.columbia.edu/tag/086N)
* [Stacks Project, Tag 09YY](https://stacks.math.columbia.edu/tag/09YY)
* [Stacks Project, Tag 09ZQ](https://stacks.math.columbia.edu/tag/09ZQ)
* [Stacks Project, Tag 09ZN](https://stacks.math.columbia.edu/tag/09ZN)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AffineAlgebraEquivalence
open DCAG.RelativeSpec

universe u

namespace DCAG.FiniteAlgebraLimitPresentation

/-! ### Transferring the finiteness conditions across the anti-equivalence -/

/-- Finiteness of an affine morphism is detected by its pushed-forward algebra. -/
lemma pushforwardAlgebra_isFinite_iff
    {Y S : Scheme.{u}} (f : Y ⟶ S) [IsAffineHom f] :
    (pushforwardAlgebra f).IsFinite ↔ IsFinite f := by
  rw [AlgebraicGeometry.isFinite_iff]
  exact ⟨fun h => ⟨inferInstance, h⟩, fun h => h.2⟩

/-- A property of ring maps stable under isomorphisms, holding for the structural maps of `B` on
sections over affine opens, also holds for those of any `A ≅ B`. -/
private lemma structure_map_app_of_iso {S : Scheme.{u}} {A B : AlgebraSheaf S} (e : A ≅ B)
    {P : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
    (hP : RingHom.RespectsIso P)
    (hB : ∀ U : S.Opens, IsAffineOpen U → P (B.hom.hom.app (.op U)).hom) :
    ∀ U : S.Opens, IsAffineOpen U → P (A.hom.hom.app (.op U)).hom := by
  intro U hU
  have hcomp : A.hom.hom.app (.op U) ≫ e.hom.right.hom.app (.op U) =
      B.hom.hom.app (.op U) := congrArg (fun f => f.hom.app (.op U)) e.hom.w
  let eU := (sheafToPresheaf (Opens.grothendieckTopology S) CommRingCat ⋙
    (evaluation _ _).obj (.op U)).mapIso ((Under.forget S.sheaf).mapIso e)
  have : IsIso (e.hom.right.hom.app (.op U)) := by
    change IsIso eU.hom
    infer_instance
  have hfin := hB U hU
  rw [← hcomp] at hfin
  exact (hP.cancel_right_isIso
    (A.hom.hom.app (.op U)) (e.hom.right.hom.app (.op U))).mp hfin

/-- Finiteness is invariant under an isomorphism of algebra sheaves. -/
lemma isFinite_of_iso {S : Scheme.{u}} {A B : AlgebraSheaf S}
    (e : A ≅ B) (hB : B.IsFinite) : A.IsFinite :=
  structure_map_app_of_iso e RingHom.finite_respectsIso hB

end DCAG.FiniteAlgebraLimitPresentation

end
