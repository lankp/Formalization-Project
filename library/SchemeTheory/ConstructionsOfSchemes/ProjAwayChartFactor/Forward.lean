/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjAwayChartFactor/Forward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic

/-!
# The morphisms into a standard open of `Proj`, on sections

Let `r` be a homogeneous element of positive degree of a graded ring `𝒜`. The bijection
`ProjF1DegreeOneChart.chartHomEquiv` between the morphisms `Y ⟶ Proj 𝒜` landing in `D₊(r)` and the
ring homomorphisms `(𝒜_r)₀ → Γ(Y, ⊤)` sends `g` to the pullback of functions along `g`.

## Main results

* `DCAG.AlgebraicGeometry.ProjAwayChartFactor.specHomEquiv_apply`: the bijection for `Spec R` is the
  action on global sections.
* `DCAG.AlgebraicGeometry.ProjAwayChartFactor.chartHomEquiv_apply`: the bijection for `D₊(r)` is the
  pullback of functions.

## References

* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ProjAwayChartFactor

universe u w

/-- The ring homomorphism that `ProjF1DegreeOneChart.specHomEquiv` attaches to `h : Z ⟶ Spec R` is
the action of `h` on global sections. -/
public theorem specHomEquiv_apply (R : CommRingCat.{u}) (Z : Scheme.{u}) (h : Z ⟶ Spec R) :
    ProjF1DegreeOneChart.specHomEquiv R Z h = (Scheme.ΓSpecIso R).inv ≫ h.appTop := by
  have key : (ΓSpec.adjunction.homEquiv Z (op R))
      (ProjF1DegreeOneChart.specHomEquiv R Z h).op = h :=
    (ΓSpec.adjunction.homEquiv Z (op R)).apply_symm_apply h
  simpa only [key] using (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
    (X := Z) (B := R) (ProjF1DegreeOneChart.specHomEquiv R Z h)).symm

variable {Y : Scheme.{u}} {σ : Type w} {R : Type u} [CommRing R] [SetLike σ R]
  [AddSubgroupClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜] {r : R} {d : ℕ}

/-- The inverse of `U.topIso` is the action of the inclusion of `U` on sections. -/
public theorem topIso_inv_eq_ι_appLE (U : (Proj 𝒜).Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge :=
  U.topIso_inv.trans (U.ι_appLE _ _ _).symm

/-- The ring homomorphism that `ProjF1DegreeOneChart.chartHomEquiv` attaches to a morphism `g`
landing in `D₊(r)` is the pullback along `g` of the functions on `D₊(r)`. -/
public theorem chartHomEquiv_apply (hr : r ∈ 𝒜 d) (hd : 0 < d)
    {g : Y ⟶ Proj 𝒜} (hg : g ⁻¹ᵁ Proj.basicOpen 𝒜 r = ⊤) :
    ProjF1DegreeOneChart.chartHomEquiv 𝒜 hr hd Y ⟨g, hg⟩ =
      Proj.awayToSection 𝒜 r ≫ g.appLE (Proj.basicOpen 𝒜 r) ⊤ hg.ge := by
  have hfac : (ProjF1DegreeOneChart.opensHomEquiv (Proj.basicOpen 𝒜 r)) ⟨g, hg⟩ ≫
      (Proj.basicOpen 𝒜 r).ι = g :=
    IsOpenImmersion.lift_fac _ _ _
  have step : ProjF1DegreeOneChart.chartHomEquiv 𝒜 hr hd Y ⟨g, hg⟩ =
      ProjF1DegreeOneChart.specHomEquiv _ Y ((Iso.refl Y).inv ≫
        (ProjF1DegreeOneChart.opensHomEquiv (Proj.basicOpen 𝒜 r)) ⟨g, hg⟩ ≫
          (Proj.basicOpenIsoSpec 𝒜 r hr hd).hom) := rfl
  have hbt : Scheme.Hom.appTop (Proj.basicOpenToSpec 𝒜 r) =
      (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 r ≫ (Proj.basicOpen 𝒜 r).topIso.inv :=
    Proj.basicOpenToSpec_app_top 𝒜 r
  have happ : Scheme.Hom.appTop
        ((ProjF1DegreeOneChart.opensHomEquiv (Proj.basicOpen 𝒜 r)) ⟨g, hg⟩) =
      Scheme.Hom.appLE ((ProjF1DegreeOneChart.opensHomEquiv (Proj.basicOpen 𝒜 r)) ⟨g, hg⟩) ⊤ ⊤
        (Scheme.Hom.preimage_top
          ((ProjF1DegreeOneChart.opensHomEquiv (Proj.basicOpen 𝒜 r)) ⟨g, hg⟩)).ge :=
    Scheme.Hom.app_eq_appLE _
  rw [step, Iso.refl_inv, Category.id_comp, specHomEquiv_apply, Scheme.Hom.comp_appTop,
    Proj.basicOpenIsoSpec_hom, hbt]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [topIso_inv_eq_ι_appLE, happ, Scheme.Hom.appLE_comp_appLE]
  simp only [hfac]

end DCAG.AlgebraicGeometry.ProjAwayChartFactor

end
