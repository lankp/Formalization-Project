/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Defs
public import TriangulatedCategories.VerdierLocalization.VerdierQuotientAdjunction

/-!
# The singularity category of an algebraic space

The singularity category `D_sg(X)` of an algebraic space `X` is the Verdier quotient of `D^b_coh(X)`
by `Perf(X)`.  An exact functor `D(𝒪_{Y₁}) ⥤ D(𝒪_{Y₂})` that preserves `D^b_coh` and `Perf` induces
an exact functor `D_sg(Y₁) ⥤ D_sg(Y₂)`; for an integral transform `Φ_K` this is `Φ_K^sg`.

## Main definitions

* `DCAG.SingularityCategory.dsgMap`: the functor on `D_sg` induced by an exact functor on
  the derived categories that preserves `D^b_coh` and `Perf`.

## Main results

* `DCAG.SingularityCategory.isFullyFaithfulOnDsg_iff`, `…isEquivalenceOnDsg_iff`: such a
  functor induces a fully faithful functor, respectively an equivalence, of singularity categories
  if and only if `dsgMap` is one.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Section 1 and Setup 4.2.
* [Stacks] The Stacks Project, Tags 05RI and 05RJ.

## Tags

singularity category, Verdier quotient, integral transform, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Definitions

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- `F` induces `G` if and only if `F` preserves `D^b_coh` and `G` commutes with `F` and the
quotient functors up to isomorphism. -/
theorem isInducedOnDsg_iff {F : D B S hS Y₁ ⥤ D B S hS Y₂} {G : Dsg Y₁ ⥤ Dsg Y₂} :
    IsInducedOnDsg F G ↔ ∃ hb : DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage F,
      Nonempty (toDsg Y₁ ⋙ G ≅ dbCohMap F hb ⋙ toDsg Y₂) :=
  Iff.rfl

/-- `F` is fully faithful on the singularity categories if and only if it induces a functor on them
that is fully faithful. -/
theorem isFullyFaithfulOnDsg_iff_exists {F : D B S hS Y₁ ⥤ D B S hS Y₂} :
    IsFullyFaithfulOnDsg F ↔
      ∃ G : Dsg Y₁ ⥤ Dsg Y₂, IsInducedOnDsg F G ∧ G.Full ∧ G.Faithful :=
  Iff.rfl

/-- `F` is an equivalence on the singularity categories if and only if it induces an equivalence
between them. -/
theorem isEquivalenceOnDsg_iff_exists {F : D B S hS Y₁ ⥤ D B S hS Y₂} :
    IsEquivalenceOnDsg F ↔ ∃ G : Dsg Y₁ ⥤ Dsg Y₂, IsInducedOnDsg F G ∧ G.IsEquivalence :=
  Iff.rfl

/-- A point lies in `fm_sg(E)` if and only if the base change to some étale germ at it is fully
faithful on the singularity categories. -/
theorem mem_fullyFaithfulLocus_iff_exists {K : D B S hS (pullback f₁ f₂)} {p : Pts S'} :
    p ∈ fullyFaithfulLocus f₁ f₂ K ↔ ∃ s : EtaleGerm S' p,
      IsFullyFaithfulOnDsg (IntegralTransform.fibreTransform f₁ f₂ s.localHom K) :=
  Iff.rfl

/-- A point lies in `FM_sg(E)` if and only if the base change to some étale germ at it is an
equivalence on the singularity categories. -/
theorem mem_equivalenceLocus_iff_exists {K : D B S hS (pullback f₁ f₂)} {p : Pts S'} :
    p ∈ equivalenceLocus f₁ f₂ K ↔ ∃ s : EtaleGerm S' p,
      IsEquivalenceOnDsg (IntegralTransform.fibreTransform f₁ f₂ s.localHom K) :=
  Iff.rfl

end Definitions

instance isTriangulated_perfDbCoh (X : AlgebraicSpaces B S hS) : (perfDbCoh X).IsTriangulated :=
  have : (Perf X).IsClosedUnderIsomorphisms := perfectProperty_isClosedUnderIsomorphisms X
  inferInstance

instance isStableUnderRetracts_perfDbCoh (X : AlgebraicSpaces B S hS) :
    (perfDbCoh X).IsStableUnderRetracts :=
  have : (Perf X).IsStableUnderRetracts := perfectProperty_isStableUnderRetracts X
  ⟨fun r h ↦ (Perf X).prop_of_retract (r.map (DbCoh X).ι) h⟩

/-- The cone of a morphism of `D^b_coh(X)` is perfect in `D^b_coh(X)` if and only if it is perfect
in `D(𝒪_X)`. -/
theorem trW_perfDbCoh_iff {X : AlgebraicSpaces B S hS} {K L : (DbCoh X).FullSubcategory}
    (f : K ⟶ L) : (perfDbCoh X).trW f ↔ (Perf X).trW f.hom := by
  have : (Perf X).IsClosedUnderIsomorphisms := perfectProperty_isClosedUnderIsomorphisms X
  refine ⟨fun ⟨Z, g, h, hT, hZ⟩ ↦ .mk _ ((DbCoh X).ι.map_distinguished _ hT) hZ, fun hf ↦ ?_⟩
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  exact ⟨Z, g, h, hT,
    ((Perf X).trW_iff_of_distinguished _ ((DbCoh X).ι.map_distinguished _ hT)).1 hf⟩

section Functor

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} (F : D B S hS Y₁ ⥤ D B S hS Y₂) [F.CommShift ℤ]
  [F.IsTriangulated] (hb : DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage F)
  (hp : Perf Y₁ ≤ (Perf Y₂).inverseImage F)

instance instCommShiftDbCohMap : (dbCohMap F hb).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

instance isTriangulated_dbCohMap : (dbCohMap F hb).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- The functor `D_sg(Y₁) ⥤ D_sg(Y₂)` induced by an exact functor on the derived categories that
preserves `D^b_coh` and `Perf` (Stacks, Tag 05RJ). -/
def dsgMap : Dsg Y₁ ⥤ Dsg Y₂ :=
  (dbCohMap F hb).mapVerdierQuotient (A := perfDbCoh Y₁) (B := perfDbCoh Y₂) (fun _ h ↦ hp _ h)
    (toDsg Y₁) (toDsg Y₂)

/-- The functor `dsgMap F` is the one that `F` induces on the Verdier quotients. -/
theorem dsgMap_eq : dsgMap F hb hp = (dbCohMap F hb).mapVerdierQuotient (A := perfDbCoh Y₁)
    (B := perfDbCoh Y₂) (fun _ h ↦ hp _ h) (toDsg Y₁) (toDsg Y₂) :=
  rfl

/-- The induced functor on `D_sg` commutes with the quotient functors. -/
def toDsgCompDsgMapIso : toDsg Y₁ ⋙ dsgMap F hb hp ≅ dbCohMap F hb ⋙ toDsg Y₂ :=
  Functor.mapVerdierQuotientIso _ _ _ _

instance instCommShiftDsgMap : (dsgMap F hb hp).CommShift ℤ :=
  Functor.instCommShiftMapVerdierQuotient _ _ _ _

instance isTriangulated_dsgMap : (dsgMap F hb hp).IsTriangulated :=
  Functor.isTriangulated_mapVerdierQuotient _ _ _ _

include hb hp in
/-- A functor on `D_sg` induced by `F` is isomorphic to `dsgMap F`. -/
theorem IsInducedOnDsg.nonempty_iso_dsgMap {G : Dsg Y₁ ⥤ Dsg Y₂} (h : IsInducedOnDsg F G) :
    Nonempty (G ≅ dsgMap F hb hp) := by
  obtain ⟨_, ⟨e⟩⟩ := isInducedOnDsg_iff.1 h
  let : Localization.Lifting (toDsg Y₁) (perfDbCoh Y₁).trW (toDsg Y₁ ⋙ G) G := ⟨Iso.refl _⟩
  let : Localization.Lifting (toDsg Y₁) (perfDbCoh Y₁).trW (dbCohMap F hb ⋙ toDsg Y₂)
    (dsgMap F hb hp) := ⟨toDsgCompDsgMapIso F hb hp⟩
  exact ⟨Localization.liftNatIso (toDsg Y₁) (perfDbCoh Y₁).trW _ _ _ _ e⟩

/-- An exact functor that preserves `D^b_coh` and `Perf` induces a fully faithful functor on
singularity categories if and only if `dsgMap F` is fully faithful. -/
theorem isFullyFaithfulOnDsg_iff :
    IsFullyFaithfulOnDsg F ↔ (dsgMap F hb hp).Full ∧ (dsgMap F hb hp).Faithful := by
  refine ⟨fun h ↦ ?_, fun h ↦ isFullyFaithfulOnDsg_iff_exists.2
    ⟨_, isInducedOnDsg_iff.2 ⟨hb, ⟨toDsgCompDsgMapIso F hb hp⟩⟩, h⟩⟩
  obtain ⟨G, h, _, _⟩ := isFullyFaithfulOnDsg_iff_exists.1 h
  obtain ⟨e⟩ := h.nonempty_iso_dsgMap F hb hp
  exact ⟨.of_iso e, .of_iso e⟩

/-- An exact functor that preserves `D^b_coh` and `Perf` induces an equivalence of singularity
categories if and only if `dsgMap F` is an equivalence. -/
theorem isEquivalenceOnDsg_iff : IsEquivalenceOnDsg F ↔ (dsgMap F hb hp).IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun h ↦ isEquivalenceOnDsg_iff_exists.2
    ⟨_, isInducedOnDsg_iff.2 ⟨hb, ⟨toDsgCompDsgMapIso F hb hp⟩⟩, h⟩⟩
  obtain ⟨G, h, _⟩ := isEquivalenceOnDsg_iff_exists.1 h
  obtain ⟨e⟩ := h.nonempty_iso_dsgMap F hb hp
  exact Functor.isEquivalence_of_iso e

/-- Isomorphic functors induce the same functors on singularity categories. -/
theorem IsInducedOnDsg.of_iso {F F' : D B S hS Y₁ ⥤ D B S hS Y₂} {G : Dsg Y₁ ⥤ Dsg Y₂}
    (h : IsInducedOnDsg F G) (e : F ≅ F') : IsInducedOnDsg F' G := by
  obtain ⟨hb, ⟨i⟩⟩ := isInducedOnDsg_iff.1 h
  have hb' : DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage F' := fun A hA ↦
    (DbCoh Y₂).prop_of_iso (e.app A) (hb A hA)
  let j : dbCohMap F hb ≅ dbCohMap F' hb' :=
    NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (e.app A.obj))
      fun f ↦ ObjectProperty.hom_ext _ (e.hom.naturality f.hom)
  exact isInducedOnDsg_iff.2 ⟨hb', ⟨i ≪≫ Functor.isoWhiskerRight j _⟩⟩

/-- Whether a functor induces a fully faithful functor on singularity categories depends only on its
isomorphism class. -/
theorem isFullyFaithfulOnDsg_congr {F F' : D B S hS Y₁ ⥤ D B S hS Y₂} (e : F ≅ F') :
    IsFullyFaithfulOnDsg F ↔ IsFullyFaithfulOnDsg F' :=
  isFullyFaithfulOnDsg_iff_exists.trans <| (exists_congr fun _ ↦
    and_congr_left' ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩).trans
    isFullyFaithfulOnDsg_iff_exists.symm

/-- A functor that induces an equivalence of singularity categories induces a fully faithful
functor on them. -/
theorem IsEquivalenceOnDsg.isFullyFaithfulOnDsg {F : D B S hS Y₁ ⥤ D B S hS Y₂}
    (h : IsEquivalenceOnDsg F) : IsFullyFaithfulOnDsg F := by
  obtain ⟨G, hG, _⟩ := isEquivalenceOnDsg_iff_exists.1 h
  exact isFullyFaithfulOnDsg_iff_exists.2 ⟨G, hG, inferInstance, inferInstance⟩

include hb hp in
/-- The functor `dsgMap F` is induced by `F`. -/
theorem isInducedOnDsg_dsgMap : IsInducedOnDsg F (dsgMap F hb hp) :=
  isInducedOnDsg_iff.2 ⟨hb, ⟨toDsgCompDsgMapIso F hb hp⟩⟩

omit [F.CommShift ℤ] [F.IsTriangulated] in
variable {F} in
/-- A functor on `D_sg` isomorphic to one induced by `F` is induced by `F`. -/
theorem IsInducedOnDsg.of_iso_right {G G' : Dsg Y₁ ⥤ Dsg Y₂} (h : IsInducedOnDsg F G) (e : G ≅ G') :
    IsInducedOnDsg F G' :=
  let ⟨hb, ⟨a⟩⟩ := isInducedOnDsg_iff.1 h
  isInducedOnDsg_iff.2 ⟨hb, ⟨Functor.isoWhiskerLeft (toDsg Y₁) e.symm ≪≫ a⟩⟩

end Functor

/-- The shift by `n` on `D_sg(X)` is induced by the shift by `n` on `D(𝒪_X)`. -/
theorem isInducedOnDsg_shiftFunctor (X : AlgebraicSpaces B S hS) (n : ℤ) :
    IsInducedOnDsg (shiftFunctor (D B S hS X) n) (shiftFunctor (Dsg X) n) := by
  have hb : DbCoh X ≤ (DbCoh X).inverseImage (shiftFunctor (D B S hS X) n) :=
    fun A hA ↦ (DbCoh X).le_shift n A hA
  let e : shiftFunctor (DbCoh X).FullSubcategory n ≅ dbCohMap (shiftFunctor (D B S hS X) n) hb :=
    Functor.fullyFaithfulCancelRight (DbCoh X).ι
      ((DbCoh X).ι.commShiftIso n ≪≫ ((DbCoh X).liftCompιIso _ _).symm)
  exact isInducedOnDsg_iff.2
    ⟨hb, ⟨((toDsg X).commShiftIso n).symm ≪≫ Functor.isoWhiskerRight e (toDsg X)⟩⟩

end DCAG.SingularityCategory
