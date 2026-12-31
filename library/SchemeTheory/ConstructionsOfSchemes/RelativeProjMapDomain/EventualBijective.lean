/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/EventualBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Morphism.ChartPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualSurjective

/-!
# Homomorphisms of graded algebras bijective in all large degrees

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras such that `A_d → B_d` is
an isomorphism for all sufficiently large `d`. Then `ψ` induces an isomorphism `Proj_S(B) ⟶
Proj_S(A)` [Stacks, Tag 07ZJ].

## Main definitions

* `EventuallyBijectiveOnSections`: over every open of the base, `A_d → B_d` is bijective on sections
  for all sufficiently large `d`.

## Main results

* `eventuallyBijectiveOnSections_of_eventually_isIso`: if `A_d → B_d` is an isomorphism for all
  large `d`, it is bijective on sections over every open for all large `d`.
* `relativeMapDomain_eq_top_of_eventually_isIso`: [Stacks, Tag 07ZJ (1)] If `A_d → B_d` is an
  isomorphism for all large `d`, then `U(ψ) = Proj_S(B)`.
* `isIso_relativeMapHom_of_eventually_isIso`: [Stacks, Tag 07ZJ (2)] If `A_d → B_d` is an
  isomorphism for all large `d`, the morphism `U(ψ) ⟶ Proj_S(A)` is an isomorphism.

## References

* [Stacks Project, Tag 07ZJ](https://stacks.math.columbia.edu/tag/07ZJ)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 07ZE](https://stacks.math.columbia.edu/tag/07ZE)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain

universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-! ### The hypothesis on sections -/

/-- Over every open of the base, `A_d → B_d` is bijective on sections for all sufficiently large
`d`. -/
def EventuallyBijectiveOnSections (ψ : SheafGradedAlgebraHom A B) : Prop :=
  ∀ U : S.Opens, ∀ᶠ d : ℕ in atTop, Function.Bijective (ψ.sectionPieceHom U d)

variable (ψ : SheafGradedAlgebraHom A B)

/-- If `A_n → B_n` is an isomorphism, it is bijective on sections over every open. -/
theorem bijective_sectionPieceHom_of_isIso {n : ℕ} (hn : IsIso (ψ.app (n : ℤ)))
    (U : S.Opens) : Function.Bijective (ψ.sectionPieceHom U n) :=
  ConcreteCategory.bijective_of_isIso ((ψ.app (n : ℤ)).app U)

/-- If `A_d → B_d` is an isomorphism for all large `d`, it is bijective on sections over every open
for all large `d`. -/
theorem eventuallyBijectiveOnSections_of_eventually_isIso
    (hψ : ∀ᶠ d : ℕ in atTop, IsIso (ψ.app (d : ℤ))) :
    EventuallyBijectiveOnSections ψ :=
  fun U ↦ hψ.mono fun _ hd ↦ bijective_sectionPieceHom_of_isIso ψ hd U

/-- If `ψ` is bijective on homogeneous sections of degree `d`, so is the degree-`d` component of the
homomorphism of the rings of sections. -/
theorem bijective_gradedAddHom_of_bijective_sectionPieceHom {U : S.Opens} {d : ℕ}
    (h : Function.Bijective (ψ.sectionPieceHom U d)) :
    Function.Bijective (GradedRingHom.gradedAddHom (ψ.sectionHom U) d) := by
  refine ⟨fun x y hxy ↦ ?_, surjective_gradedAddHom_of_surjective_sectionPieceHom ψ h.2⟩
  obtain ⟨-, a, rfl⟩ := x
  obtain ⟨-, b, rfl⟩ := y
  have h0 : ψ.sectionHom U (DirectSum.of (A.sectionPieces U) d a) =
      ψ.sectionHom U (DirectSum.of (A.sectionPieces U) d b) := congrArg Subtype.val hxy
  rw [ψ.sectionHom_of U a, ψ.sectionHom_of U b] at h0
  exact Subtype.ext
    (congrArg (DirectSum.of (A.sectionPieces U) d) (h.1 (DirectSum.of_injective d h0)))

/-- If `A_d → B_d` is an isomorphism for all large `d`, the homomorphism of the rings of sections
over an open is bijective in all large degrees. -/
theorem eventually_bijective_gradedAddHom
    (hψ : ∀ᶠ d : ℕ in atTop, IsIso (ψ.app (d : ℤ))) (V : S.Opens) :
    ∀ᶠ d : ℕ in atTop,
      Function.Bijective (GradedRingHom.gradedAddHom (ψ.sectionHom V) d) :=
  (eventuallyBijectiveOnSections_of_eventually_isIso ψ hψ V).mono fun _ hd ↦
    bijective_gradedAddHom_of_bijective_sectionPieceHom ψ hd

/-! ### The domain of definition -/

/-- If `A_d → B_d` is an isomorphism for all large `d`, the morphism `Proj B(V) ⟶ Proj A(V)` is
defined everywhere. -/
theorem chartDomain_eq_top_of_eventually_isIso
    (hψ : ∀ᶠ d : ℕ in atTop, IsIso (ψ.app (d : ℤ))) (V : S.Opens) :
    ψ.chartDomain V = ⊤ :=
  RelativeProjChain.mapDomain_eq_top_of_eventually_bijective (A.grading V) (B.grading V)
    (ψ.sectionHom V) (eventually_bijective_gradedAddHom ψ hψ V)

/-- [Stacks, Tag 07ZJ (1)] If `A_d → B_d` is an isomorphism for all large `d`, then `U(ψ) =
Proj_S(B)`. -/
theorem relativeMapDomain_eq_top_of_eventually_isIso
    (hψ : ∀ᶠ d : ℕ in atTop, IsIso (ψ.app (d : ℤ))) :
    ψ.relativeMapDomain = ⊤ :=
  (ψ.relativeMapDomain_unique ⊤ fun V _ ↦
    (chartDomain_eq_top_of_eventually_isIso ψ hψ V).symm).symm

/-! ### The isomorphism -/

/-- [Stacks, Tag 07ZJ (2)] If `A_d → B_d` is an isomorphism for all large `d`, the morphism `U(ψ) ⟶
Proj_S(A)` is an isomorphism. -/
theorem isIso_relativeMapHom_of_eventually_isIso
    (hψ : ∀ᶠ d : ℕ in atTop, IsIso (ψ.app (d : ℤ))) :
    IsIso (RelativeProjMap.relativeMapHom ψ) :=
  RelativeProjMap.of_forall_chart ψ (P := MorphismProperty.isomorphisms Scheme.{u}) fun V ↦
    RelativeProjChain.isIso_mapHom_of_eventually_bijective (A.grading V.1) (B.grading V.1)
      (ψ.sectionHom V.1) (eventually_bijective_gradedAddHom ψ hψ V.1)

end DCAG.AlgebraicGeometry.RelativeProjMapDomain

end
