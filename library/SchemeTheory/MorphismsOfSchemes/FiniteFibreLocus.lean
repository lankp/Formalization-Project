/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.FiniteFibreLocus.Defs

/-!
# The points over which a closed subset has finite fibre

Let $f \colon X \to Y$ be a morphism of schemes and $S$ a subset of $X$.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton_iff_forall_quasiFiniteAt`: for a
  quasi-compact morphism locally of finite type, the fibre over $y$ is finite if and only if the
  morphism is quasi-finite at all points over $y$.
* `AlgebraicGeometry.Scheme.Hom.isOpen_finiteFibreLocus`: for proper $f$ and closed $S$, the set
  `finiteFibreLocus` is open.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem mem_finiteFibreLocus {S : Set X} {y : Y} :
    y ∈ f.finiteFibreLocus S ↔ (S ∩ f ⁻¹' {y}).Finite := .rfl

/-- The fibre over $y$ of a quasi-compact morphism locally of finite type is finite if and only if
the morphism is quasi-finite at all points over $y$. -/
theorem finite_preimage_singleton_iff_forall_quasiFiniteAt [LocallyOfFiniteType f]
    [QuasiCompact f] (y : Y) : (f ⁻¹' {y}).Finite ↔ ∀ x, f x = y → f.QuasiFiniteAt x := by
  have e := (f.fiberHomeo y).toEquiv
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField y)))
  have := LocallyOfFiniteType.jacobsonSpace (f.fiberToSpecResidueField y)
  constructor
  · rintro h x rfl
    have := h.to_subtype
    have := Finite.of_equiv _ e.symm
    exact quasiFiniteAt_iff_isOpen_singleton_asFiber.2 (isOpen_discrete _)
  · intro h
    have : DiscreteTopology (f.fiber y) := discreteTopology_iff_isOpen_singleton.2 fun z ↦ by
      obtain ⟨⟨x, rfl⟩, rfl⟩ := (f.fiberHomeo y).symm.surjective z
      exact quasiFiniteAt_iff_isOpen_singleton_asFiber.1 (h x rfl)
    have : Finite (f.fiber y) := finite_of_compact_of_discrete
    have := Finite.of_equiv _ e
    exact Set.toFinite _

/-- For a proper morphism, the set of the points with finite fibre is open. -/
theorem isOpen_setOf_finite_preimage_singleton [IsProper f] :
    IsOpen {y : Y | (f ⁻¹' {y}).Finite} := by
  have h : {y : Y | (f ⁻¹' {y}).Finite}ᶜ = f '' (f.quasiFiniteLocus : Set X)ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
      f.finite_preimage_singleton_iff_forall_quasiFiniteAt, not_forall, Set.mem_image,
      SetLike.mem_coe, mem_quasiFiniteLocus]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, h, hx⟩, fun ⟨x, h, hx⟩ ↦ ⟨x, hx, h⟩⟩
  rw [← isClosed_compl_iff, h]
  exact f.isClosedMap _ f.quasiFiniteLocus.2.isClosed_compl

/-- For a proper morphism $f$ and a closed subset $S$ of $X$, the set of the points $y$ of $Y$ such
that $S \cap f^{-1}(y)$ is finite is open. -/
theorem isOpen_finiteFibreLocus [IsProper f] {S : Set X} (hS : IsClosed S) :
    IsOpen (f.finiteFibreLocus S) := by
  let i := (Scheme.IdealSheafData.vanishingIdeal ⟨S, hS⟩).subschemeι
  have hi : Set.range i = S := by simp [i]
  convert (i ≫ f).isOpen_setOf_finite_preimage_singleton using 1
  ext y
  rw [mem_finiteFibreLocus, Set.mem_ofPred_eq, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.preimage_comp, ← Set.finite_image_iff i.isClosedEmbedding.injective.injOn,
    Set.image_preimage_eq_inter_range, hi, Set.inter_comm]

/-- The points of a finite closed subset of a Jacobson space are closed. -/
theorem _root_.IsClosed.isClosed_singleton_of_finite {T : Type*} [TopologicalSpace T]
    [JacobsonSpace T] {S : Set T} (hS : IsClosed S) (hf : S.Finite) {x : T} (hx : x ∈ S) :
    IsClosed ({x} : Set T) := by
  have := hf.to_subtype
  have : JacobsonSpace S := .of_isClosedEmbedding hS.isClosedEmbedding_subtypeVal
  simpa using hS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete {(⟨x, hx⟩ : S)})

end AlgebraicGeometry.Scheme.Hom
