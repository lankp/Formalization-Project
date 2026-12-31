/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjF1DegreeOneChart/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms into a standard open of `Proj`

Let `r` be a homogeneous element of positive degree of a graded ring `𝒜`.  Morphisms
`X ⟶ Proj 𝒜` with image in `D₊(r)` correspond to ring maps `𝒜_{(r)} → Γ(X, 𝒪)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.opensHomEquiv`: morphisms into an open subscheme.
* `DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.specHomEquiv`: morphisms into an affine scheme.
* `DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv`: morphisms into `D₊(r)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.map_irrelevant_eq_top_of_isUnit`: a ring map that
  sends an element of positive degree to a unit maps the irrelevant ideal to generators of the unit
  ideal.

## References

* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ProjF1DegreeOneChart

universe u w

variable {X Y : Scheme.{u}}

/-- Morphisms into an open subscheme `U` are the morphisms into `Y` under which the preimage of `U`
is everything. -/
def opensHomEquiv (U : Y.Opens) :
    {g : X ⟶ Y // g ⁻¹ᵁ U = ⊤} ≃ (X ⟶ U.toScheme) where
  toFun g := IsOpenImmersion.lift U.ι g.1 (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact show y ∈ g.1 ⁻¹ᵁ U by rw [g.2]; trivial)
  invFun h := ⟨h ≫ U.ι, by
    rw [Scheme.Hom.comp_preimage, U.ι_preimage_self]
    simp⟩
  left_inv g := Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  right_inv h := (cancel_mono U.ι).mp (IsOpenImmersion.lift_fac _ _ _)

/-- Morphisms `X ⟶ Spec R` correspond to ring maps `R ⟶ Γ(X, ⊤)`, by the adjunction of `Γ` and
`Spec`. -/
@[ega "I 2.2.4"]
def specHomEquiv (R : CommRingCat.{u}) (X : Scheme.{u}) :
    (X ⟶ Spec R) ≃ (R ⟶ Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (op R)).symm.trans (opEquiv _ _)

variable {σ : Type w} {R : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- If a ring map `φ` sends an element of positive degree to a unit, the image of the irrelevant
ideal generates the unit ideal. -/
theorem map_irrelevant_eq_top_of_isUnit (φ : R →+* Γ(X, ⊤)) {r : R} {d : ℕ}
    (hd : 0 < d) (hr : r ∈ 𝒜 d) (hu : IsUnit (φ r)) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map φ = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hr)) hu

/-- Morphisms `X ⟶ Proj 𝒜` under which the preimage of `D₊(r)` is everything correspond to ring maps
`𝒜_{(r)} ⟶ Γ(X, ⊤)`. -/
def chartHomEquiv {r : R} {d : ℕ} (hr : r ∈ 𝒜 d) (hd : 0 < d) (X : Scheme.{u}) :
    {g : X ⟶ Proj 𝒜 // g ⁻¹ᵁ Proj.basicOpen 𝒜 r = ⊤} ≃
      (CommRingCat.of (HomogeneousLocalization.Away 𝒜 r) ⟶ Γ(X, ⊤)) :=
  (opensHomEquiv (Proj.basicOpen 𝒜 r)).trans
    (((Iso.refl X).homCongr (Proj.basicOpenIsoSpec 𝒜 r hr hd)).trans
      (specHomEquiv _ X))

/-- Two morphisms into `D₊(r)` that induce the same ring map on `𝒜_{(r)}` are equal. -/
theorem eq_of_chartHomEquiv_eq {r : R} {d : ℕ} (hr : r ∈ 𝒜 d) (hd : 0 < d)
    {g₁ g₂ : X ⟶ Proj 𝒜} (h₁ : g₁ ⁻¹ᵁ Proj.basicOpen 𝒜 r = ⊤)
    (h₂ : g₂ ⁻¹ᵁ Proj.basicOpen 𝒜 r = ⊤)
    (h : chartHomEquiv 𝒜 hr hd X ⟨g₁, h₁⟩ = chartHomEquiv 𝒜 hr hd X ⟨g₂, h₂⟩) :
    g₁ = g₂ :=
  congrArg Subtype.val ((chartHomEquiv 𝒜 hr hd X).injective h)

end DCAG.AlgebraicGeometry.ProjF1DegreeOneChart
