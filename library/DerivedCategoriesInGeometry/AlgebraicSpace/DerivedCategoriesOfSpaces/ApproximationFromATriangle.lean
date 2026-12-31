/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationFromATriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportTriangles
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Approximation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.CohomologyOnSites.Perfect.DistinguishedTrianglesGeneral

/-!
# Approximation and distinguished triangles

Let `E₁ ⟶ E₂ ⟶ E₃ ⟶ E₁[1]` be a distinguished triangle of `D(𝒪_F)`, for an algebraic space `F`,
with `E₁` perfect and supported on a subset `T` of `|F|`.  An approximation of `E₃` by a perfect
object supported on `T` gives one of `E₂`.

## Main results

* `AlgebraicGeometry.Space.exists_isPerfect_approximation_of_distinguished`
* `AlgebraicGeometry.Space.approximationHolds_of_distinguished`: the same in terms of
  `AlgebraicGeometry.Space.ApproximationHolds`.

## References

* [Stacks Project, Tag 08G9](https://stacks.math.columbia.edu/tag/08G9)
* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
* [Stacks Project, Tag 08HI](https://stacks.math.columbia.edu/tag/08HI)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

namespace AlgebraicGeometry.Space

/-! ### The four and five lemmas on the cohomology sequences of two triangles -/

section Diagram

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]

/-- A morphism `φ` of triangles of `D(A)` gives a commuting square on `Hⁱ` for the first maps. -/
private theorem homologyFunctor_map_comm₁ {U U' : Triangle (DerivedCategory A)} (φ : U ⟶ U')
    (i : ℤ) : (DerivedCategory.homologyFunctor A i).map U.mor₁ ≫
        (DerivedCategory.homologyFunctor A i).map φ.hom₂ =
      (DerivedCategory.homologyFunctor A i).map φ.hom₁ ≫
        (DerivedCategory.homologyFunctor A i).map U'.mor₁ := by
  rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₁]

/-- A morphism `φ` of triangles of `D(A)` gives a commuting square on `Hⁱ` for the second maps. -/
private theorem homologyFunctor_map_comm₂ {U U' : Triangle (DerivedCategory A)} (φ : U ⟶ U')
    (i : ℤ) : (DerivedCategory.homologyFunctor A i).map U.mor₂ ≫
        (DerivedCategory.homologyFunctor A i).map φ.hom₃ =
      (DerivedCategory.homologyFunctor A i).map φ.hom₂ ≫
        (DerivedCategory.homologyFunctor A i).map U'.mor₂ := by
  rw [← Functor.map_comp, ← Functor.map_comp, φ.comm₂]

/-- Let `φ` be a morphism of distinguished triangles of `D(A)`.  If `Hⁱ⁻¹(φ₃)` is an epimorphism,
`Hⁱ(φ₁)` and `Hⁱ(φ₃)` are isomorphisms and `Hⁱ⁺¹(φ₁)` is a monomorphism, then `Hⁱ(φ₂)` is an
isomorphism. -/
private theorem isIso_homologyFunctor_map_hom₂ {U U' : Triangle (DerivedCategory A)}
    (hU : U ∈ distTriang (DerivedCategory A)) (hU' : U' ∈ distTriang (DerivedCategory A))
    (φ : U ⟶ U') (i : ℤ)
    (h₀ : Epi ((DerivedCategory.homologyFunctor A (i - 1)).map φ.hom₃))
    (h₁ : IsIso ((DerivedCategory.homologyFunctor A i).map φ.hom₁))
    (h₃ : IsIso ((DerivedCategory.homologyFunctor A i).map φ.hom₃))
    (h₄ : Mono ((DerivedCategory.homologyFunctor A (i + 1)).map φ.hom₁)) :
    IsIso ((DerivedCategory.homologyFunctor A i).map φ.hom₂) := by
  let H := DerivedCategory.homologyFunctor A 0
  let row (V : Triangle (DerivedCategory A)) :=
    ComposableArrows.mk₄ (H.homologySequenceδ V (i - 1) i (by lia))
      ((DerivedCategory.homologyFunctor A i).map V.mor₁)
      ((DerivedCategory.homologyFunctor A i).map V.mor₂)
      (H.homologySequenceδ V i (i + 1) rfl)
  have hexact (V : Triangle (DerivedCategory A)) (hV : V ∈ distTriang (DerivedCategory A)) :
      (row V).Exact :=
    ComposableArrows.exact_of_δ₀
      (H.homologySequence_exact₁ V hV (i - 1) i (by lia)).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀
        (H.homologySequence_exact₂ V hV i).exact_toComposableArrows
        (H.homologySequence_exact₃ V hV i (i + 1) rfl).exact_toComposableArrows)
  let diagram : row U ⟶ row U' :=
    ComposableArrows.homMk₄
      ((DerivedCategory.homologyFunctor A (i - 1)).map φ.hom₃)
      ((DerivedCategory.homologyFunctor A i).map φ.hom₁)
      ((DerivedCategory.homologyFunctor A i).map φ.hom₂)
      ((DerivedCategory.homologyFunctor A i).map φ.hom₃)
      ((DerivedCategory.homologyFunctor A (i + 1)).map φ.hom₁)
      (H.homologySequenceδ_naturality φ (i - 1) i (by lia)).symm
      (homologyFunctor_map_comm₁ φ i)
      (homologyFunctor_map_comm₂ φ i)
      (H.homologySequenceδ_naturality φ i (i + 1) rfl).symm
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hexact U hU) (hexact U' hU')
    diagram h₀ h₁ h₃ h₄

/-- Let `φ` be a morphism of distinguished triangles of `D(A)`.  If `Hⁱ(φ₁)` and `Hⁱ(φ₃)` are
epimorphisms and `Hⁱ⁺¹(φ₁)` is a monomorphism, then `Hⁱ(φ₂)` is an epimorphism. -/
private theorem epi_homologyFunctor_map_hom₂ {U U' : Triangle (DerivedCategory A)}
    (hU : U ∈ distTriang (DerivedCategory A)) (hU' : U' ∈ distTriang (DerivedCategory A))
    (φ : U ⟶ U') (i : ℤ)
    (h₀ : Epi ((DerivedCategory.homologyFunctor A i).map φ.hom₁))
    (h₂ : Epi ((DerivedCategory.homologyFunctor A i).map φ.hom₃))
    (h₃ : Mono ((DerivedCategory.homologyFunctor A (i + 1)).map φ.hom₁)) :
    Epi ((DerivedCategory.homologyFunctor A i).map φ.hom₂) := by
  let H := DerivedCategory.homologyFunctor A 0
  let row (V : Triangle (DerivedCategory A)) :=
    ComposableArrows.mk₃
      ((DerivedCategory.homologyFunctor A i).map V.mor₁)
      ((DerivedCategory.homologyFunctor A i).map V.mor₂)
      (H.homologySequenceδ V i (i + 1) rfl)
  have hexact (V : Triangle (DerivedCategory A)) (hV : V ∈ distTriang (DerivedCategory A)) :
      (row V).Exact :=
    ComposableArrows.exact_of_δ₀
      (H.homologySequence_exact₂ V hV i).exact_toComposableArrows
      (H.homologySequence_exact₃ V hV i (i + 1) rfl).exact_toComposableArrows
  let diagram : row U ⟶ row U' :=
    ComposableArrows.homMk₃
      ((DerivedCategory.homologyFunctor A i).map φ.hom₁)
      ((DerivedCategory.homologyFunctor A i).map φ.hom₂)
      ((DerivedCategory.homologyFunctor A i).map φ.hom₃)
      ((DerivedCategory.homologyFunctor A (i + 1)).map φ.hom₁)
      (homologyFunctor_map_comm₁ φ i)
      (homologyFunctor_map_comm₂ φ i)
      (H.homologySequenceδ_naturality φ i (i + 1) rfl).symm
  exact Abelian.epi_of_epi_of_epi_of_mono diagram (hexact U hU) (hexact U' hU') h₀ h₂ h₃

end Diagram

/-! ### Approximation of the second vertex -/

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Let `E₁ ⟶ E₂ ⟶ E₃ ⟶ E₁[1]` be a distinguished triangle of `D(𝒪_F)` with `E₁` perfect and
supported on `T`, and let `α : R ⟶ E₃` be a morphism from a perfect object supported on `T` that is
an isomorphism on `Hⁱ` for `i > m` and surjective on `Hᵐ`.  Then there is such a morphism to `E₂`.
-/
theorem exists_isPerfect_approximation_of_distinguished
    (T : Set (points B S hS F)) (m : ℤ)
    (Tri : Triangle (DerivedCategory (Modules.{u, u} B S hS F hF)))
    (hTri : Tri ∈ distTriang (DerivedCategory (Modules.{u, u} B S hS F hF)))
    (hperf₁ : (smallEtaleRingedSite B S hS F hF).IsPerfect Tri.obj₁)
    (hsupp₁ : CohomologySupportedOn B S hS F hF T Tri.obj₁)
    (R : DerivedCategory (Modules.{u, u} B S hS F hF))
    (hperfR : (smallEtaleRingedSite B S hS F hF).IsPerfect R)
    (hsuppR : CohomologySupportedOn B S hS F hF T R)
    (α : R ⟶ Tri.obj₃)
    (hiso : ∀ i : ℤ, m < i →
      IsIso ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).map α))
    (hepi : Epi ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) m).map α)) :
    ∃ (P : DerivedCategory (Modules.{u, u} B S hS F hF)) (φ : P ⟶ Tri.obj₂),
      (smallEtaleRingedSite B S hS F hF).IsPerfect P ∧
        CohomologySupportedOn B S hS F hF T P ∧
        (∀ i : ℤ, m < i →
          IsIso ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).map φ)) ∧
        Epi ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) m).map φ) := by
  obtain ⟨P, f, g, hP⟩ := distinguished_cocone_triangle₂ (α ≫ Tri.mor₃)
  obtain ⟨φ, hφ₁, hφ₂⟩ :=
    complete_distinguished_triangle_morphism₂ (Triangle.mk f g (α ≫ Tri.mor₃)) Tri hP hTri
      (𝟙 Tri.obj₁) α (by simp)
  let ψ : Triangle.mk f g (α ≫ Tri.mor₃) ⟶ Tri :=
    { hom₁ := 𝟙 Tri.obj₁, hom₂ := φ, hom₃ := α
      comm₁ := hφ₁, comm₂ := hφ₂, comm₃ := by simp }
  have hid (j : ℤ) : IsIso ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) j).map ψ.hom₁) :=
    have : IsIso ψ.hom₁ := inferInstanceAs (IsIso (𝟙 Tri.obj₁))
    Functor.map_isIso _ _
  refine ⟨P, φ, RingedSite.isPerfect_obj₂_of_distinguished_general _ _ hP hperf₁ hperfR,
    cohomologySupportedOn_obj₂_of_distinguished B S hS F hF T
      (Triangle.mk f g (α ≫ Tri.mor₃)) hP hsupp₁ hsuppR, ?_, ?_⟩
  · intro i hi
    have hprev : Epi ((DerivedCategory.homologyFunctor
        (Modules.{u, u} B S hS F hF) (i - 1)).map ψ.hom₃) := by
      rcases eq_or_lt_of_le (show m ≤ i - 1 by lia) with heq | hlt
      · rw [← heq]
        exact hepi
      · have := hiso (i - 1) hlt
        exact IsIso.epi_of_iso _
    have := hid (i + 1)
    exact isIso_homologyFunctor_map_hom₂ hP hTri ψ i hprev (hid i) (hiso i hi)
      (IsIso.mono_of_iso _)
  · have := hid m
    have := hid (m + 1)
    exact epi_homologyFunctor_map_hom₂ hP hTri ψ m (IsIso.epi_of_iso _) hepi (IsIso.mono_of_iso _)

/-- Let `E₁ ⟶ E ⟶ E' ⟶ E₁[1]` be a distinguished triangle of `D(𝒪_F)` with `E₁` perfect and
supported on `T`, and `E` and `E'` in `D_QCoh(𝒪_F)`.  If approximation holds for `(T, E', m)`, then
it holds for `(T, E, m)`. -/
theorem approximationHolds_of_distinguished
    (T : Set (points B S hS F)) (m : ℤ)
    (Tri : Triangle (DerivedCategory (Modules.{u, u} B S hS F hF)))
    (hTri : Tri ∈ distTriang (DerivedCategory (Modules.{u, u} B S hS F hF)))
    (hperf₁ : (smallEtaleRingedSite B S hS F hF).IsPerfect Tri.obj₁)
    (hsupp₁ : CohomologySupportedOn B S hS F hF T Tri.obj₁)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS F hF) (hE : E.obj = Tri.obj₂)
    (E' : QuasicoherentDerivedCategory.{u, u} B S hS F hF) (hE' : E'.obj = Tri.obj₃)
    (happrox : ApproximationHolds B S hS F hF T E' m) :
    ApproximationHolds B S hS F hF T E m := by
  obtain ⟨Eobj, Eprop⟩ := E
  obtain ⟨E'obj, E'prop⟩ := E'
  subst hE hE'
  obtain ⟨R, hperfR, hsuppR, α, hiso, hepi⟩ := happrox
  obtain ⟨P, φ, hPperf, hPsupp, hPiso, hPepi⟩ :=
    exists_isPerfect_approximation_of_distinguished B S hS F hF T m Tri hTri hperf₁ hsupp₁ R
      hperfR hsuppR α hiso hepi
  exact ⟨P, hPperf, hPsupp, φ, hPiso, hPepi⟩

end AlgebraicGeometry.Space
