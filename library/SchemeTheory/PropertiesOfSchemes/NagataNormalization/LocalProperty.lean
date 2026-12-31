/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NagataNormalization/LocalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.Nagata.Descent
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.MoreOnAlgebra.DiscreteValuationRing.RamificationIndex
public import Preliminaries.MoreOnAlgebra.Topological
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.PropertiesOfSchemes.LocalRingProperty
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Local properties of rings on all affine opens

Let `P` be a local property of commutative rings, `CommRing.PropertyIsLocal`. A scheme is locally
`P`, `AlgebraicGeometry.IsLocally`, if every point has an affine open neighbourhood whose ring of
functions has `P`.

## Main results

* `AlgebraicGeometry.IsLocally.forall_affineOpens`: then this holds for every affine open.
* `AlgebraicGeometry.isLocally_iff_exists_openCover`: being locally `P` is local.
* `AlgebraicGeometry.isLocally_open`: it passes to open subschemes.
* `CommRing.isNagataRing_propertyIsLocal`: to be a Nagata ring is a local property.

## References

* [Stacks Project, Tag 01OR](https://stacks.math.columbia.edu/tag/01OR)
* [Stacks Project, Tag 033X](https://stacks.math.columbia.edu/tag/033X)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace CommRing

variable {P : (R : Type u) → [CommRing R] → Prop}

/-- A local property of commutative rings is invariant under isomorphisms. -/
theorem PropertyIsLocal.of_ringEquiv (hP : PropertyIsLocal P) {R S : Type u}
    [CommRing R] [CommRing S] (e : R ≃+* S) (hR : P R) : P S := by
  let : Algebra R S := e.toRingHom.toAlgebra
  have hbij : Function.Bijective (algebraMap R S) := e.bijective
  let : IsLocalization.Away (1 : R) S :=
    IsLocalization.away_of_isUnit_of_bijective S isUnit_one hbij
  exact hP.localizationAwayPreserves 1 S hR

/-- To be a Nagata ring is a local property. -/
theorem isNagataRing_propertyIsLocal :
    PropertyIsLocal (fun (R : Type u) [CommRing R] ↦ IsNagataRing R) where
  localizationAwayPreserves {R} _ f S _ _ _ hR :=
    isNagataRing_of_isLocalization R (Submonoid.powers f) S hR
  ofLocalizationSpan {R} _ ι _ f hf hloc := by
    refine (isUniversallyJapaneseRing_and_isNagataRing_of_localizationSpan (Set.range f) hf
      (fun g ↦ Localization.Away g.val)).2 ?_
    rintro ⟨r, i, rfl⟩
    exact hloc i

end CommRing

namespace AlgebraicGeometry

variable {P : (R : Type u) → [CommRing R] → Prop} {X : Scheme.{u}}

/-- A scheme that is locally `P` has an affine open cover whose rings of functions have `P`. -/
private theorem exists_affineOpenCover_of_isLocally (P : (R : Type u) → [CommRing R] → Prop)
    (X : Scheme.{u}) (hX : IsLocally P X) :
    ∃ (ι : Type u) (U : ι → X.affineOpens),
      IsOpenCover (fun i ↦ (U i : X.Opens)) ∧ ∀ i, P Γ(X, (U i).1) := by
  classical
  choose U hUmem hUP using hX
  exact ⟨X, U, top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hUmem x⟩, hUP⟩

/-- If a scheme is locally `P` for a local property `P`, then the ring of functions on every affine
open has `P`. -/
theorem IsLocally.forall_affineOpens (hP : CommRing.PropertyIsLocal P) (hX : IsLocally P X)
    (V : X.affineOpens) : P Γ(X, V.1) := by
  obtain ⟨ι, U, hcover, hUP⟩ := exists_affineOpenCover_of_isLocally P X hX
  induction V using of_affine_open_cover U hcover.iSup_eq_top with
  | basicOpen W f hW =>
    have := W.2.isLocalization_basicOpen f
    exact hP.localizationAwayPreserves f Γ(X, X.basicOpen f) hW
  | openCover W s hs h =>
    refine hP.ofLocalizationSpan (ι := {x // x ∈ s}) (fun g ↦ g.1) (by simpa using hs) ?_
    intro g
    have := W.2.isLocalization_basicOpen g.1
    exact hP.of_ringEquiv (IsLocalization.algEquiv (Submonoid.powers g.1)
      Γ(X, X.basicOpen g.1) (Localization.Away g.1)).toRingEquiv (h g)
  | hU i => exact hUP i

/-- A scheme is locally `P` if and only if the ring of functions on every affine open has `P`. -/
@[stacks 01OR "part (1) iff part (2)"]
theorem isLocally_iff_forall_affineOpens (hP : CommRing.PropertyIsLocal P) (X : Scheme.{u}) :
    IsLocally P X ↔ ∀ U : X.affineOpens, P Γ(X, U.1) := by
  refine ⟨fun hX ↦ hX.forall_affineOpens hP, fun h x ↦ ?_⟩
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  exact ⟨⟨W, hW⟩, hxW, h ⟨W, hW⟩⟩

/-- An open subscheme of a scheme that is locally `P` is locally `P`. -/
@[stacks 01OR "open subschemes"]
theorem isLocally_open (hP : CommRing.PropertyIsLocal P) (X : Scheme.{u}) (hX : IsLocally P X)
    (U : X.Opens) : IsLocally P U.toScheme := by
  rw [isLocally_iff_forall_affineOpens hP]
  intro V
  exact hP.of_ringEquiv (U.ι.appIso V.1).commRingCatIsoToRingEquiv
    (hX.forall_affineOpens hP ⟨U.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion U.ι⟩)

/-- A scheme is locally `P` if and only if it has a cover by open subschemes that are. -/
@[stacks 01OR "part (1) iff part (4)"]
theorem isLocally_iff_exists_openCover (hP : CommRing.PropertyIsLocal P) (X : Scheme.{u}) :
    IsLocally P X ↔
      ∃ (ι : Type u) (U : ι → X.Opens),
        IsOpenCover U ∧ ∀ i, IsLocally P (U i).toScheme := by
  refine ⟨fun hX ↦ ⟨PUnit, fun _ ↦ ⊤, by simp [IsOpenCover],
    fun _ ↦ isLocally_open hP X hX ⊤⟩, ?_⟩
  rintro ⟨ι, U, hcover, hU⟩ x
  obtain ⟨i, hxi⟩ := hcover.exists_mem x
  obtain ⟨V, hxV, hPV⟩ := hU i ⟨x, hxi⟩
  exact ⟨⟨(U i).ι ''ᵁ V.1, V.2.image_of_isOpenImmersion (U i).ι⟩, ⟨⟨x, hxi⟩, hxV, rfl⟩, hPV⟩

end AlgebraicGeometry

/-- The ring of functions on an affine open of a Nagata scheme is a Nagata ring. -/
theorem IsNagataScheme.isNagataRing_sections {X : Scheme.{u}} (hX : IsNagataScheme X)
    (U : X.affineOpens) : IsNagataRing Γ(X, (U : X.Opens)) :=
  AlgebraicGeometry.IsLocally.forall_affineOpens CommRing.isNagataRing_propertyIsLocal hX U
