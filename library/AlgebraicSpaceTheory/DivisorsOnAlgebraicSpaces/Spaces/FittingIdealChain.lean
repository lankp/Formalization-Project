/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingIdealChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections

/-!
# The sections of the Fitting ideal sheaves over affine étale charts

Let `F` be an algebraic space and `G` an `𝒪_F`-module that is cartesian on affine charts and has
finite sections over them; a quasi-coherent module of finite type is one. The sections of `Fit_r(G)`
over an affine étale chart `U` are the `r`-th Fitting ideal of the `𝒪_F(U)`-module `G(U)`.

## Main results

* `AlgebraicGeometry.Space.fittingIdeal_obj_eq_fittingIdealOnChart` is this statement.
* `Ideal.mem_of_map_mem_pi_faithfullyFlat`: membership in an ideal can be tested on a finite family
  of ring maps whose product is faithfully flat.

## Implementation notes

The sections of `𝒪_F` that restrict into the Fitting ideals over all smaller affine charts form a
sheaf of ideals, by faithfully flat descent. Its sections over an affine chart are the Fitting ideal
there, so it is the sheaf `AlgebraicGeometry.Space.fittingIdeal`.

## References

* [Stacks Project, Tag 0CZ3](https://stacks.math.columbia.edu/tag/0CZ3)
* [Stacks Project, Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w m

/-! ### Descent of membership in an ideal along a finite faithfully flat family -/

/-- An element of a ring lies in an ideal if its image lies in the extended ideal for each of
finitely many ring maps whose product is faithfully flat. -/
theorem Ideal.mem_of_map_mem_pi_faithfullyFlat {A : Type u} [CommRing A]
    {ι : Type v} [Finite ι] {R : ι → Type w} [∀ i, CommRing (R i)] (f : ∀ i, A →+* R i)
    (hff : (RingHom.pi f).FaithfullyFlat) (I : Ideal A) {x : A}
    (hx : ∀ i, f i x ∈ I.map (f i)) : x ∈ I := by
  let : Algebra A (∀ i, R i) := (RingHom.pi f).toAlgebra
  have : Module.FaithfullyFlat A (∀ i, R i) := hff
  have hmap : I.map (RingHom.pi f) = Ideal.pi fun i ↦ I.map (f i) := by
    refine Ideal.piOrderIso.injective (funext fun i ↦ ?_)
    change (I.map (RingHom.pi f)).map (Pi.evalRingHom R i) =
      (Ideal.pi fun i ↦ I.map (f i)).map (Pi.evalRingHom R i)
    exact (Ideal.map_map _ _).trans (Ideal.map_evalRingHom_pi (I := fun i ↦ I.map (f i)) i).symm
  exact (Ideal.comap_map_eq_self_of_faithfullyFlat (A := A) (B := ∀ i, R i) I) ▸
    (show RingHom.pi f x ∈ I.map (RingHom.pi f) from hmap ▸ hx)

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### The sheaf of ideals given by the Fitting ideals on affine charts -/

/-- The sections of `𝒪_F` that restrict into the `r`-th Fitting ideal over every smaller affine
étale chart. -/
private noncomputable def chartFittingSubpresheaf (G : Modules.{u, m} B S hS F hF)
    (hfin : ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)))
    (r : ℕ) :
    (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).val.Submodule where
  obj X :=
    ({  carrier := {a | ∀ (W : SmallEtale B S hS F)
          (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
          (g : W ⟶ X.unop),
            chartRestrict (hF := hF) g a ∈ @fittingIdealOnChart B S hS F hF G r W (hfin W hW)}
        add_mem' := fun ha hb W hW g ↦ by
          rw [map_add]
          exact Ideal.add_mem _ (ha W hW g) (hb W hW g)
        zero_mem' := fun W hW g ↦ by
          rw [map_zero]
          exact Ideal.zero_mem _
        smul_mem' := fun c x ha W hW g ↦ by
          rw [smul_eq_mul, map_mul]
          exact Ideal.mul_mem_left _ _ (ha W hW g) } : Ideal (chartRing B S hS F hF X.unop))
  map f := fun a ha W hW g ↦ chartRestrict_comp_apply (hF := hF) f.unop g a ▸ ha W hW (g ≫ f.unop)

/-- The sections that restrict into the Fitting ideals over the smaller affine étale charts satisfy
the sheaf condition. -/
private theorem mem_chartFittingSubpresheaf_of_sieveOfSection_mem (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hfin : ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)))
    (r : ℕ) {X : SmallEtale B S hS F} (a : chartRing B S hS F hF X)
    (hcov : (chartFittingSubpresheaf G hfin r).toSubfunctor.sieveOfSection a ∈
      SmallEtale.topology B S hS F X) :
    a ∈ (chartFittingSubpresheaf G hfin r).obj (op X) := by
  intro W hW g
  have := hfin W hW
  obtain ⟨n, z, φ, hzaff, hzT, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS F hF hW
      (GrothendieckTopology.pullback_stable (SmallEtale.topology B S hS F) g hcov)
  refine Ideal.mem_of_map_mem_pi_faithfullyFlat
    (fun i ↦ chartRestrict (hF := hF) (φ i)) hff _ fun i ↦ ?_
  rw [← fittingIdealOnChart_baseChange_of_isCartesianOnAffineCharts G hG r hW (hzaff i) (φ i),
    ← chartRestrict_comp_apply]
  have h : chartRestrict (hF := hF) (𝟙 (z i)) (chartRestrict (hF := hF) (φ i ≫ g) a) ∈
      @fittingIdealOnChart B S hS F hF G r (z i) (hfin (z i) (hzaff i)) :=
    hzT i (z i) (hzaff i) (𝟙 (z i))
  rwa [chartRestrict_id, RingHom.id_apply] at h

/-- The sheaf of ideals of the sections of `𝒪_F` that restrict into the `r`-th Fitting ideal over
every smaller affine étale chart. -/
private noncomputable def chartFittingIdeal (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hfin : ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)))
    (r : ℕ) :
    (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).Submodule where
  toSubmodule := chartFittingSubpresheaf G hfin r
  isSheaf X a hcov :=
    mem_chartFittingSubpresheaf_of_sieveOfSection_mem G hG hfin r (X := X.unop) a hcov

/-- The sections of `chartFittingIdeal` over an affine étale chart are the Fitting ideal there. -/
private theorem mem_chartFittingIdeal_affine_iff (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hfin : ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)))
    (r : ℕ) {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (a : chartRing B S hS F hF U) :
    a ∈ (chartFittingIdeal G hG hfin r).toSubmodule.obj (op U) ↔
      a ∈ @fittingIdealOnChart B S hS F hF G r U (hfin U hU) := by
  refine ⟨fun ha ↦ ?_, fun ha W hW g ↦ ?_⟩
  · have h := ha U hU (𝟙 U)
    rwa [chartRestrict_id, RingHom.id_apply] at h
  · have := hfin U hU
    rw [fittingIdealOnChart_baseChange_of_isCartesianOnAffineCharts G hG r hU hW g]
    exact Ideal.mem_map_of_mem _ ha

/-! ### The sections of the Fitting ideal sheaves -/

/-- The sections of the `r`-th Fitting ideal sheaf over an affine étale chart are the `r`-th Fitting
ideal of the sections of the module. -/
@[stacks 0CZ3 "the chartwise characterisation, in nonnegative degree"]
theorem fittingIdeal_obj_eq_fittingIdealOnChart (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hfin : ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)))
    (r : ℕ) {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    (fittingIdeal B S hS F hF G r).toSubmodule.obj (op U) =
      @fittingIdealOnChart B S hS F hF G r U (hfin U hU) := by
  have hle : fittingIdeal B S hS F hF G r ≤ chartFittingIdeal G hG hfin r :=
    fittingIdeal_le G r fun V hV b _ hb ↦
      (mem_chartFittingIdeal_affine_iff G hG hfin r hV b).mpr hb
  have := hfin U hU
  exact le_antisymm
    (fun a ha ↦ (mem_chartFittingIdeal_affine_iff G hG hfin r hU a).mp
      (PresheafOfModules.Submodule.le_iff.mp (SheafOfModules.Submodule.le_iff.mp hle) (op U) ha))
    fun a ha ↦ mem_fittingIdeal_of_mem_fittingIdealOnChart G r U hU a ha

end AlgebraicGeometry.Space

end
