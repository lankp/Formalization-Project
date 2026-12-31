/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Cancellation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource

/-!
# Morphisms of the site and their étale charts

Let `P` be a property of morphisms of schemes that is étale local on the source and target. A
morphism of the big fppf site of `S` with property `P` has it on every étale chart.

## Main results

* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.of_commSq_etale`: in a commutative square with
  two étale sides, `P` passes from one of the other sides to the opposite one.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map`: the statement on charts.
* `AlgebraicGeometry.Space.isFlat_yoneda_map`,
  `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_yoneda_map`: flat morphisms and morphisms
  locally of finite presentation.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
* [Stacks Project, Tag 03XP](https://stacks.math.columbia.edu/tag/03XP)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace IsEtaleLocalOnSourceAndTarget

variable {P : MorphismProperty Scheme.{u}} (hP : IsEtaleLocalOnSourceAndTarget P)

include hP

/-- Let `P` be étale local on the source and target. If `h ≫ b = a ≫ k` with `a` and `b` étale and
`k` has `P`, then `h` has `P`. -/
theorem of_commSq_etale {U' V' V U : Scheme.{u}} (a : U' ⟶ V) (b : V' ⟶ U) (k : V ⟶ U)
    (h : U' ⟶ V') (ha : Etale a) (hb : Etale b) (hk : P k) (w : h ≫ b = a ≫ k) : P h := by
  have hm : Etale (pullback.lift a h w.symm) :=
    MorphismProperty.of_postcomp (W := @Etale.{u}) (W' := @Etale.{u}) _ (pullback.fst k b)
      inferInstance (by rwa [pullback.lift_fst])
  rw [← pullback.lift_snd a h w.symm]
  exact hP.precomp.precomp _ hm _ (hP.pullbackSnd_of_etale k hk b hb)

end IsEtaleLocalOnSourceAndTarget

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `P` be étale local on the source and target. A morphism of the big fppf site of `S` whose
morphism of schemes has `P` satisfies `P` on every étale chart
(`AlgebraicGeometry.Space.HoldsOnEveryEtaleChart`, [Stacks, Tag 03MJ]). -/
theorem holdsOnEveryEtaleChart_yoneda_map {P : MorphismProperty Scheme.{u}}
    (hP : IsEtaleLocalOnSourceAndTarget P) {V U : BigFppfOver B S hS} (k : V ⟶ U)
    (hk : P ((BigFppfOver.toScheme B S hS).map k)) :
    HoldsOnEveryEtaleChart B S hS P (yoneda.map k) := by
  intro U' V' a b h ha hb hsq
  obtain ⟨α, rfl⟩ := yoneda.map_surjective a
  obtain ⟨β, rfl⟩ := yoneda.map_surjective b
  have hsite : h ≫ β = α ≫ k := yoneda.map_injective (by simpa using hsq)
  refine hP.of_commSq_etale ((BigFppfOver.toScheme B S hS).map α)
    ((BigFppfOver.toScheme B S hS).map β) ((BigFppfOver.toScheme B S hS).map k) _
    ((presheaf_yoneda_map_etale_iff B S hS α).1 ha)
    ((presheaf_yoneda_map_etale_iff B S hS β).1 hb) hk ?_
  simpa using congrArg (BigFppfOver.toScheme B S hS).map hsite

/-- A morphism of the big fppf site of `S` whose morphism of schemes is flat is a flat morphism of
algebraic spaces ([Stacks, Tag 03ML]). -/
theorem isFlat_yoneda_map {V U : BigFppfOver B S hS} (k : V ⟶ U)
    (hk : Flat ((BigFppfOver.toScheme B S hS).map k)) :
    IsFlat B S hS (yoneda.map k) :=
  holdsOnEveryEtaleChart_yoneda_map B S hS Flat.isEtaleLocalOnSourceAndTarget k hk

/-- A morphism of the big fppf site of `S` whose morphism of schemes is locally of finite
presentation is a morphism of algebraic spaces locally of finite presentation ([Stacks, Tag 03XP]).
-/
theorem isLocallyOfFinitePresentation_yoneda_map {V U : BigFppfOver B S hS} (k : V ⟶ U)
    (hk : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map k)) :
    IsLocallyOfFinitePresentation B S hS (yoneda.map k) :=
  holdsOnEveryEtaleChart_yoneda_map B S hS
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget k hk

end Space

end AlgebraicGeometry

end
