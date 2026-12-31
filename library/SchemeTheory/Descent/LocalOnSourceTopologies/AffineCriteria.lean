/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnSourceTopologies/AffineCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.Descent.Morphisms.SyntomicScheme

/-!
# Affine criteria for source locality in the fppf and smooth topologies

Let `P` be a property of morphisms of schemes that is Zariski local on source and target, and stable
under precomposition with flat morphisms locally of finite presentation (with smooth morphisms).
Then `P` is local on the source for the fppf (smooth) topology if it descends along surjective such
morphisms of affine schemes.

## Main results

* `AlgebraicGeometry.affine_descent_of_quasiCompactCover`: descent of `P` along a quasi-compact
  covering of an affine scheme.
* `AlgebraicGeometry.isLocalAtSource_fppf_of_affine_descent`: the criterion for the fppf topology.
* `AlgebraicGeometry.isLocalAtSource_smooth_of_affine_descent`: the criterion for the smooth
  topology.

## References

* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- A covering family for the precoverage attached to a morphism property is jointly
surjective. -/
theorem Scheme.jointlySurjective_precoverage (Q : MorphismProperty Scheme.{u}) :
    Scheme.JointlySurjective (Scheme.precoverage Q) where
  exists_eq {X} R hR x := by
    obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
    obtain ⟨i, hi⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp hR).1 x
    exact ⟨Y i, f i, ⟨i⟩, hi⟩

/-- Being flat and locally of finite presentation is Zariski local on the source. -/
theorem isZariskiLocalAtSource_flat_inf_locallyOfFinitePresentation :
    IsZariskiLocalAtSource (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  let : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  MorphismProperty.IsLocalAtSource.inf _ _

/-- Being flat and locally of finite presentation is preserved by precomposition with an open
immersion. -/
theorem respectsLeft_isOpenImmersion_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.RespectsLeft
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      (@IsOpenImmersion.{u}) :=
  let := isZariskiLocalAtSource_flat_inf_locallyOfFinitePresentation.{u}
  ⟨fun i _ _ hf ↦ IsZariskiLocalAtSource.comp
    (P := (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})) hf i⟩

variable {Q : MorphismProperty Scheme.{u}}

/-- A property that is Zariski local on the source descends along a quasi-compact `Q`-covering
of an affine scheme, provided it descends along surjective `Q`-morphisms of affine schemes. -/
theorem affine_descent_of_quasiCompactCover (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] [Q.RespectsLeft (@IsOpenImmersion.{u})]
    [IsZariskiLocalAtSource Q]
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (U : Scheme.Cover.{v} (Scheme.precoverage Q) X)
    [QuasiCompactCover U.toPreZeroHypercover] (hU : ∀ i, P (U.f i ≫ f))
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Q g → P (g ≫ f) → P f) : P f := by
  obtain ⟨V, r, hfinite, hopen⟩ := QuasiCompactCover.exists_hom U
  have : Finite V.I₀ := hfinite
  exact affine_descent_of_refinement P f U V r hopen hU hAffine
    (IsZariskiLocalAtSource.sigmaDesc (P := Q) V.map_prop)

/-- A property that is Zariski local on the source descends along a covering for the precoverage
of a morphism property `Q` consisting of open morphisms, provided it descends along surjective
`Q`-morphisms of affine schemes. -/
private theorem affine_descent_of_isOpenMap_cover (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] [Q.RespectsLeft (@IsOpenImmersion.{u})]
    [IsZariskiLocalAtSource Q] (hQ : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y), Q g → IsOpenMap g)
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (U : (Scheme.precoverage Q).ZeroHypercover.{u + 1} X) (hU : ∀ i, P (U.f i ≫ f))
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Q g → P (g ≫ f) → P f) : P f :=
  have : QuasiCompactCover U.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap fun i ↦ hQ _ (Scheme.Cover.map_prop U i)
  affine_descent_of_quasiCompactCover P f U hU hAffine

/-- A property of morphisms of schemes which is Zariski local on the source and on the target,
which is preserved by precomposition with flat morphisms locally of finite presentation, and
which descends along surjective flat morphisms locally of finite presentation of affine schemes,
is fppf local on the source. -/
@[stacks 036H "fppf case"]
theorem isLocalAtSource_fppf_of_affine_descent (P : MorphismProperty Scheme.{u})
    [P.RespectsLeft (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})]
    [IsZariskiLocalAtSource P] [IsZariskiLocalAtTarget P]
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Flat g → LocallyOfFinitePresentation g →
        P (g ≫ f) → P f) :
    P.IsLocalAtSource Scheme.fppfPrecoverage := by
  have := Scheme.jointlySurjective_precoverage
    (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
  have := isZariskiLocalAtSource_flat_inf_locallyOfFinitePresentation.{u}
  have := respectsLeft_isOpenImmersion_flat_inf_locallyOfFinitePresentation.{u}
  refine isLocalAtSource_of_affineCriterion (P := P)
    (Q := (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
    (K := Scheme.fppfPrecoverage) (fun U i ↦ ?_) (fun {X Y} _ _ f U hU ↦ ?_)
  · exact Scheme.Cover.map_prop U i
  · exact affine_descent_of_isOpenMap_cover P (fun g hg ↦ by
      have : Flat g := hg.1
      have : LocallyOfFinitePresentation g := hg.2
      exact Scheme.Hom.isOpenMap g) f U hU
      fun g f hg hQg hcomp ↦ hAffine g f hg hQg.1 hQg.2 hcomp

/-- A property of morphisms of schemes which is Zariski local on the source and on the target,
which is preserved by precomposition with smooth morphisms, and which descends along surjective
smooth morphisms of affine schemes, is smooth local on the source. -/
@[stacks 036H "smooth case"]
theorem isLocalAtSource_smooth_of_affine_descent (P : MorphismProperty Scheme.{u})
    [P.RespectsLeft (@Smooth.{u})] [IsZariskiLocalAtSource P] [IsZariskiLocalAtTarget P]
    (hAffine : ∀ {X' X Y : Scheme.{u}} [IsAffine X'] [IsAffine X] [IsAffine Y]
      (g : X' ⟶ X) (f : X ⟶ Y), Surjective g → Smooth g → P (g ≫ f) → P f) :
    P.IsLocalAtSource (Scheme.precoverage (@Smooth.{u})) := by
  have := precoverage_isStableUnderBaseChange (@Smooth.{u})
  have := Scheme.jointlySurjective_precoverage (@Smooth.{u})
  have hzls : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have := @IsZariskiLocalAtSource.respectsLeft_isOpenImmersion _ hzls
  refine isLocalAtSource_of_affineCriterion (P := P) (Q := @Smooth.{u})
    (K := Scheme.precoverage (@Smooth.{u})) (fun U i ↦ ?_) (fun {X Y} _ _ f U hU ↦ ?_)
  · exact Scheme.Cover.map_prop U i
  · exact affine_descent_of_isOpenMap_cover P (fun g hg ↦ by
      have : Smooth g := hg
      exact Scheme.Hom.isOpenMap g) f U hU hAffine

end AlgebraicGeometry

end
