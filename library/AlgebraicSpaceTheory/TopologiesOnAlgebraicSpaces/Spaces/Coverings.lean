/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Coverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Syntomic
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# Coverings of algebraic spaces in the five topologies

A family of morphisms of algebraic spaces over `S` with common target is a syntomic, smooth or étale
covering if its members have this property and their images cover the points of the target.  It is
an fppf covering if its members are flat and locally of finite presentation and their images cover
the points, and an fpqc covering if its members are flat and every morphism from an affine scheme to
the target has a finite affine fpqc covering that factors through the family.

## Main definitions

* `AlgebraicGeometry.Space.IsFpqcCovering`, `AlgebraicGeometry.Space.IsFppfCovering`,
  `AlgebraicGeometry.Space.IsSyntomicCovering`, `AlgebraicGeometry.Space.IsSmoothCovering`,
  `AlgebraicGeometry.Space.IsEtaleCovering`
* `AlgebraicGeometry.Space.Topology`: the five topologies.
* `AlgebraicGeometry.Space.Topology.precoverage`: their coverings as a precoverage.  A property of
  morphisms is local on the base, or on the source, if it satisfies Mathlib's `IsLocalAtTarget`, or
  `IsLocalAtSource`, for this precoverage.

## Main results

* `AlgebraicGeometry.Space.IsFpqcCovering.reindex`,
  `AlgebraicGeometry.Space.IsFppfCovering.reindex`,
  `AlgebraicGeometry.Space.IsEtaleCovering.reindex`: a covering stays one along a surjection of
  index types.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03MQ, 03Y8, 03YH, 041A, 041C, 041E,
  06EP
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Joint surjectivity on points -/

/-- A family of morphisms of presheaves with common target is jointly surjective if the images of
the maps on points cover the points of the target. -/
abbrev IsJointlySurjective {I : Type v} {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ Y) : Prop :=
  (⋃ i, Set.range (pointsMap B S hS (X i) (f i))) = Set.univ

/-- A family is jointly surjective if and only if every point of the target is in the image of a
member. -/
theorem isJointlySurjective_iff {I : Type v} {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ Y) :
    IsJointlySurjective B S hS X f ↔
      ∀ y : points B S hS Y, ∃ i, ∃ x : points B S hS (X i),
        pointsMap B S hS (X i) (f i) x = y := by
  rw [IsJointlySurjective, Set.iUnion_eq_univ_iff]
  simp only [Set.mem_range]

/-- A constant nonempty family is jointly surjective if and only if its member is surjective. -/
theorem isJointlySurjective_const_iff {I : Type v} [Nonempty I]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsJointlySurjective B S hS (fun _ : I ↦ X) (fun _ ↦ f) ↔ IsSurjective B S hS f := by
  rw [IsJointlySurjective, Set.iUnion_const, Set.range_eq_univ]

/-- A jointly surjective family stays one along a surjection of index types. -/
theorem isJointlySurjective_reindex {I : Type v} {J : Type w}
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, X i ⟶ Y} (h : IsJointlySurjective B S hS X f) {σ : J → I}
    (hσ : Function.Surjective σ) :
    IsJointlySurjective B S hS (fun j ↦ X (σ j)) (fun j ↦ f (σ j)) :=
  (hσ.iUnion_comp fun i ↦ Set.range (pointsMap B S hS (X i) (f i))).trans h

/-! ### Fpqc coverings -/

/-- **Stacks 03MQ.** A family of flat morphisms with common target `Y` is an *fpqc covering* if for
every morphism `h` from an affine scheme `T` of the site to `Y` there is a finite fpqc covering of
`T` by affine schemes whose members, followed by `h`, factor through the family. -/
@[stacks 03MQ]
abbrev IsFpqcCovering {I : Type v} {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : ∀ i, X i ⟶ Y) : Prop :=
  (∀ i, IsFlat B S hS (f i)) ∧ ∀ (T : BigAffineFppf B S hS)
      (h : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj T) ⟶ Y),
      ∃ U : PreZeroHypercover.{u + 1} T, Finite U.I₀ ∧
        Presieve.map (BigAffineFppf.toScheme B S hS) U.presieve₀ ∈
          Scheme.fpqcPrecoverage ((BigAffineFppf.toScheme B S hS).obj T) ∧
        ∀ j : U.I₀, ∃ i : I, ∃ a : yoneda.obj
            ((BigAffineFppf.inclusion B S hS).obj (U.X j)) ⟶ X i, a ≫ f i =
              yoneda.map ((BigAffineFppf.inclusion B S hS).map (U.f j)) ≫ h

/-- An fpqc covering stays one along a surjection of index types. -/
theorem IsFpqcCovering.reindex {I : Type v} {J : Type w}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, X i ⟶ Y} (h : IsFpqcCovering B S hS f) {σ : J → I}
    (hσ : Function.Surjective σ) : IsFpqcCovering B S hS (fun j ↦ f (σ j)) := by
  refine ⟨fun j ↦ h.1 (σ j), fun T g ↦ ?_⟩
  obtain ⟨U, hfin, hmem, hrefine⟩ := h.2 T g
  refine ⟨U, hfin, hmem, fun k ↦ ?_⟩
  obtain ⟨i, a, ha⟩ := hrefine k
  obtain ⟨j, rfl⟩ := hσ i
  exact ⟨j, a, ha⟩

/-! ### Fppf coverings -/

/-- **Stacks 03Y8.** A family of morphisms of algebraic spaces with common target is an *fppf
covering* if its members are flat and locally of finite presentation and their images cover the
points of the target. -/
@[stacks 03Y8]
structure IsFppfCovering {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F) : Prop where
  /-- The target is an algebraic space. -/
  target_isAlgebraicSpace : IsAlgebraicSpace B S hS F
  /-- Every source is an algebraic space. -/
  source_isAlgebraicSpace : ∀ i, IsAlgebraicSpace B S hS (X i)
  /-- Every member is flat. -/
  flat : ∀ i, IsFlat B S hS (f i)
  /-- Every member is locally of finite presentation. -/
  locallyOfFinitePresentation : ∀ i, IsLocallyOfFinitePresentation B S hS (f i)
  /-- The images of the members cover the points of the target. -/
  jointly_surjective : (⋃ i, Set.range (pointsMap B S hS (X i) (f i))) = Set.univ

/-- An fppf covering stays one along a surjection of index types. -/
theorem IsFppfCovering.reindex {I : Type v} {J : Type w}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, X i ⟶ F} (h : IsFppfCovering B S hS X f) {σ : J → I}
    (hσ : Function.Surjective σ) :
    IsFppfCovering B S hS (fun j ↦ X (σ j)) (fun j ↦ f (σ j)) where
  target_isAlgebraicSpace := h.target_isAlgebraicSpace
  source_isAlgebraicSpace j := h.source_isAlgebraicSpace (σ j)
  flat j := h.flat (σ j)
  locallyOfFinitePresentation j := h.locallyOfFinitePresentation (σ j)
  jointly_surjective := isJointlySurjective_reindex B S hS h.jointly_surjective hσ

/-! ### Syntomic coverings -/

/-- **Stacks 041A.** A family of morphisms of algebraic spaces with common target is a *syntomic
covering* if its members are syntomic and their images cover the points of the target. -/
@[stacks_fixed 041A]
structure IsSyntomicCovering {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F) : Prop where
  /-- The target is an algebraic space. -/
  target_isAlgebraicSpace : IsAlgebraicSpace B S hS F
  /-- Every source is an algebraic space. -/
  source_isAlgebraicSpace : ∀ i, IsAlgebraicSpace B S hS (X i)
  /-- Every member is syntomic. -/
  syntomic : ∀ i, IsSyntomic B S hS (f i)
  /-- The images of the members cover the points of the target. -/
  jointly_surjective : (⋃ i, Set.range (pointsMap B S hS (X i) (f i))) = Set.univ

/-! ### Smooth coverings -/

/-- **Stacks 041C.** A family of morphisms of algebraic spaces with common target is a *smooth
covering* if its members are smooth and their images cover the points of the target. -/
@[stacks 041C]
structure IsSmoothCovering {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F) : Prop where
  /-- The target is an algebraic space. -/
  target_isAlgebraicSpace : IsAlgebraicSpace B S hS F
  /-- Every source is an algebraic space. -/
  source_isAlgebraicSpace : ∀ i, IsAlgebraicSpace B S hS (X i)
  /-- Every member is smooth. -/
  smooth : ∀ i, IsSmooth B S hS (f i)
  /-- The images of the members cover the points of the target. -/
  jointly_surjective : (⋃ i, Set.range (pointsMap B S hS (X i) (f i))) = Set.univ

/-! ### Étale coverings -/

/-- **Stacks 041E.** A family of morphisms of algebraic spaces with common target is an *étale
covering* if its members are étale and their images cover the points of the target. -/
@[stacks 041E]
structure IsEtaleCovering {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F) : Prop where
  /-- The target is an algebraic space. -/
  target_isAlgebraicSpace : IsAlgebraicSpace B S hS F
  /-- Every source is an algebraic space. -/
  source_isAlgebraicSpace : ∀ i, IsAlgebraicSpace B S hS (X i)
  /-- Every member is étale. -/
  etale : ∀ i, IsEtale B S hS (f i)
  /-- The images of the members cover the points of the target. -/
  jointly_surjective : (⋃ i, Set.range (pointsMap B S hS (X i) (f i))) = Set.univ

/-- An étale covering stays one along a surjection of index types. -/
theorem IsEtaleCovering.reindex {I : Type v} {J : Type w}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, X i ⟶ F} (h : IsEtaleCovering B S hS X f) {σ : J → I}
    (hσ : Function.Surjective σ) :
    IsEtaleCovering B S hS (fun j ↦ X (σ j)) (fun j ↦ f (σ j)) where
  target_isAlgebraicSpace := h.target_isAlgebraicSpace
  source_isAlgebraicSpace j := h.source_isAlgebraicSpace (σ j)
  etale j := h.etale (σ j)
  jointly_surjective := isJointlySurjective_reindex B S hS h.jointly_surjective hσ

/-! ### The five topologies -/

/-- **Stacks 03YH.** The five topologies on algebraic spaces. -/
@[stacks_fixed 03YH "the five topologies"]
inductive Topology where
  /-- The fpqc topology. -/
  | fpqc
  /-- The fppf topology. -/
  | fppf
  /-- The syntomic topology. -/
  | syntomic
  /-- The smooth topology. -/
  | smooth
  /-- The étale topology. -/
  | etale
  deriving DecidableEq

/-- **Stacks 03YH.** A family of morphisms of algebraic spaces with common target is a covering for
the topology `τ`. -/
@[stacks 03YH "covering families"]
abbrev Topology.IsCovering (τ : Topology)
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (Yi : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : ∀ i, Yi i ⟶ Y) : Prop :=
  IsAlgebraicSpace B S hS Y ∧
    (∀ i, IsAlgebraicSpace B S hS (Yi i)) ∧
      match τ with
      | .fpqc => IsFpqcCovering B S hS g
      | .fppf => IsFppfCovering B S hS Yi g
      | .syntomic => IsSyntomicCovering B S hS Yi g
      | .smooth => IsSmoothCovering B S hS Yi g
      | .etale => IsEtaleCovering B S hS Yi g

/-- **Stacks 03YH.** The precoverage of the `τ`-coverings on the category of algebraic spaces over
`S`. -/
@[stacks 03YH "the precoverage"]
def Topology.precoverage (τ : Topology)
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Precoverage (AlgebraicSpaces B S hS) where
  coverings Y := {R | ∃ (I : Type v)
      (Yi : I → AlgebraicSpaces B S hS) (g : ∀ i, Yi i ⟶ Y),
      R = Presieve.ofArrows Yi g ∧
        τ.IsCovering B S hS (fun i ↦ (Yi i).obj) (fun i ↦ (g i).hom)}

add_to_stacks 03YH "locality on the base" CategoryTheory.MorphismProperty.IsLocalAtTarget

add_to_stacks 06EP CategoryTheory.MorphismProperty.IsLocalAtSource

end AlgebraicGeometry.Space

end
