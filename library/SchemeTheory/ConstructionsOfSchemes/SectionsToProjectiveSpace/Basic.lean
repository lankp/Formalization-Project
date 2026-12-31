/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionsToProjectiveSpace/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace

/-!
# The morphism to projective space of a generating family of global sections

Let `X` be a scheme. Global sections `t₀, …, tₙ` of `𝒪_X` that generate the unit ideal give a
morphism `X ⟶ ℙⁿ_ℤ` ([Stacks, Tag 01NE]).

## Main definitions

* `DCAG.SectionsToProjectiveSpace.coordRing`, `coordGrading`: `ℤ[T₀, …, Tₙ]` in the universe of the
  base, graded by total degree.
* `DCAG.SectionsToProjectiveSpace.sectionsHom`: The ring homomorphism `ℤ[T₀, …, Tₙ] → Γ(X, 𝒪_X)`
  sending `Tᵢ` to `sᵢ`.
* `DCAG.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse`: The morphism to projective space of
  a family of global sections of `𝒪_X` that generate the unit ideal ([Stacks, Tag 01NE]).

## Main results

* `DCAG.SectionsToProjectiveSpace.map_irrelevant_eq_top`: The image of the irrelevant ideal under
  the ring map given by a family of sections that generates the unit ideal is the unit ideal.
* `DCAG.SectionsToProjectiveSpace.preimage_basicOpen`: The inverse image of the `i`-th standard
  chart `D₊(Tᵢ)` of projective space is the nonvanishing locus of `sᵢ`.
* `DCAG.SectionsToProjectiveSpace.iSup_basicOpen_eq_top`: The nonvanishing loci of the `sᵢ`, that is
  the inverse images of the standard charts, cover `X`.
* `DCAG.SectionsToProjectiveSpace.span_range_unit_smul`,
  `DCAG.SectionsToProjectiveSpace.span_range_comp`: a family that generates the unit ideal still
  does so after multiplication by a unit and under a ring map.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.SectionsToProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The homogeneous coordinate ring -/

/-- The homogeneous coordinate ring `ℤ[T₀, …, Tₙ]` of the integral model of `ℙⁿ`, in the universe
of the base scheme. -/
abbrev coordRing (n : ℕ) : Type u := MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ)

/-- The grading by total degree on `DCAG.SectionsToProjectiveSpace.coordRing`. -/
abbrev coordGrading (n : ℕ) : ℕ → Submodule (ULift.{u} ℤ) (coordRing.{u} n) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)

/-- The unique ring homomorphism out of the universe copy of `ℤ`. -/
def coeffHom (R : Type*) [Ring R] : ULift.{u} ℤ →+* R :=
  (Int.castRingHom R).comp (ULift.ringEquiv).toRingHom

/-- Each variable is homogeneous of degree one. -/
theorem X_mem_coordGrading_one {n : ℕ} (i : Fin (n + 1)) :
    (MvPolynomial.X i : coordRing.{u} n) ∈ coordGrading.{u} n 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ i)

/-! ### Stability of the spanning hypothesis -/

section Span

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Scaling a family by a unit does not change the ideal it spans. -/
theorem span_range_unit_smul (u : Rˣ) (s : Fin m → R) :
    Ideal.span (Set.range fun i ↦ (u : R) * s i) = Ideal.span (Set.range s) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro - ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro - ⟨i, rfl⟩
    have h : s i = (↑u⁻¹ : R) * ((u : R) * s i) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [SetLike.mem_coe, h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- A family spanning the unit ideal still spans the unit ideal after a ring homomorphism. -/
theorem span_range_comp (φ : R →+* S) (s : Fin m → R)
    (hs : Ideal.span (Set.range s) = ⊤) :
    Ideal.span (Set.range fun i ↦ φ (s i)) = ⊤ := by
  have h : (Set.range fun i ↦ φ (s i)) = φ '' Set.range s := by
    rw [← Set.range_comp]; rfl
  rw [h, ← Ideal.map_span, hs, Ideal.map_top]

end Span

/-! ### The morphism -/

variable {X : Scheme.{u}} {n : ℕ}

/-- The ring homomorphism `ℤ[T₀, …, Tₙ] → Γ(X, 𝒪_X)` sending `Tᵢ` to `sᵢ`. -/
def sectionsHom (s : Fin (n + 1) → Γ(X, ⊤)) : coordRing.{u} n →+* Γ(X, ⊤) :=
  MvPolynomial.eval₂Hom (coeffHom _) s

/-- The homomorphism `sectionsHom s` sends the variable `Tᵢ` to `sᵢ`. -/
@[simp] theorem sectionsHom_X (s : Fin (n + 1) → Γ(X, ⊤)) (i : Fin (n + 1)) :
    sectionsHom s (MvPolynomial.X i) = s i := by
  simp [sectionsHom]

/-- The image of the irrelevant ideal under the ring map given by a family of sections that
generates the unit ideal is the unit ideal. -/
theorem map_irrelevant_eq_top (s : Fin (n + 1) → Γ(X, ⊤))
    (hs : Ideal.span (Set.range s) = ⊤) :
    (HomogeneousIdeal.irrelevant (coordGrading.{u} n)).toIdeal.map (sectionsHom s) = ⊤ := by
  rw [eq_top_iff, ← hs, Ideal.span_le]
  rintro - ⟨i, rfl⟩
  rw [SetLike.mem_coe, ← sectionsHom_X s i]
  exact Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (X_mem_coordGrading_one i))

/-- The morphism to projective space of a family of global sections of `𝒪_X` that generate the unit
ideal ([Stacks, Tag 01NE]). -/
def toProjectiveSpaceAtUniverse (s : Fin (n + 1) → Γ(X, ⊤))
    (hs : Ideal.span (Set.range s) = ⊤) : X ⟶ projectiveSpaceAtUniverse.{u} n :=
  Proj.fromOfGlobalSections (coordGrading.{u} n) (sectionsHom s) (map_irrelevant_eq_top s hs)

/-- The morphism depends on the family of sections only, not on the proof that it spans. -/
theorem toProjectiveSpaceAtUniverse_congr {s s' : Fin (n + 1) → Γ(X, ⊤)} (h : s = s')
    (hs : Ideal.span (Set.range s) = ⊤) (hs' : Ideal.span (Set.range s') = ⊤) :
    toProjectiveSpaceAtUniverse s hs = toProjectiveSpaceAtUniverse s' hs' := by
  subst h; rfl

variable (s : Fin (n + 1) → Γ(X, ⊤)) (hs : Ideal.span (Set.range s) = ⊤)

/-- The inverse image of the `i`-th standard chart `D₊(Tᵢ)` of projective space is the nonvanishing
locus of `sᵢ`. -/
theorem preimage_basicOpen (i : Fin (n + 1)) :
    toProjectiveSpaceAtUniverse s hs ⁻¹ᵁ Proj.basicOpen (coordGrading.{u} n)
        (MvPolynomial.X i) = X.basicOpen (s i) := by
  rw [show X.basicOpen (s i) = X.basicOpen (sectionsHom s (MvPolynomial.X i)) by
    rw [sectionsHom_X]]
  exact Proj.fromOfGlobalSections_preimage_basicOpen (coordGrading.{u} n) (sectionsHom s)
    (map_irrelevant_eq_top s hs) Nat.one_pos (X_mem_coordGrading_one i)

include hs in
/-- The nonvanishing loci of the `sᵢ`, that is the inverse images of the standard charts, cover `X`.
-/
theorem iSup_basicOpen_eq_top : ⨆ i, X.basicOpen (s i) = ⊤ :=
  (iSup_range (g := fun t : Γ(X, ⊤) ↦ X.basicOpen t) (f := s)).symm.trans
    (iSup_basicOpen_of_span_eq_top (X := X) ⊤ (Set.range s) hs)

/-- The restriction of the morphism to the `i`-th standard chart is
`AlgebraicGeometry.Proj.toBasicOpenOfGlobalSections`. -/
theorem resLE_toProjectiveSpaceAtUniverse (i : Fin (n + 1)) :
    (toProjectiveSpaceAtUniverse s hs).resLE
        (Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i))
        (X.basicOpen (sectionsHom s (MvPolynomial.X i)))
        (Proj.fromOfGlobalSections_preimage_basicOpen (coordGrading.{u} n) (sectionsHom s)
          (map_irrelevant_eq_top s hs) Nat.one_pos (X_mem_coordGrading_one i)).ge =
      Proj.toBasicOpenOfGlobalSections (coordGrading.{u} n) (sectionsHom s) rfl Nat.one_pos
        (X_mem_coordGrading_one i) :=
  Proj.fromOfGlobalSections_resLE (coordGrading.{u} n) (sectionsHom s)
    (map_irrelevant_eq_top s hs) Nat.one_pos (X_mem_coordGrading_one i)

/-! ### Restriction of global functions -/

/-- Restriction of a global section along an inclusion of opens, as a map of sections of the
structure sheaves of the open subschemes. -/
abbrev resOfLE {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) (a : Γ(V.toScheme, ⊤)) :
    Γ(U.toScheme, ⊤) := (X.homOfLE h).appTop a

/-- Restriction of global functions of an open subscheme is restriction of sections of `𝒪_X`. -/
theorem topIso_inv_homOfLE_appTop {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    V.topIso.inv ≫ (X.homOfLE h).appTop = X.presheaf.map (homOfLE h).op ≫ U.topIso.inv :=
  (X.restrictFunctorΓ.inv.naturality (homOfLE h).op).symm

end DCAG.SectionsToProjectiveSpace
