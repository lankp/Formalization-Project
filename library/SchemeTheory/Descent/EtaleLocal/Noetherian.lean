/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Étale coverings by locally Noetherian schemes

## Main results

* `AlgebraicGeometry.isLocallyNoetherian_of_etale_jointlySurjective`: a scheme with an étale
  covering by locally Noetherian schemes is locally Noetherian.

## References

* [Stacks Project, Tag 033E](https://stacks.math.columbia.edu/tag/033E)
* [Stacks Project, Tag 04QX](https://stacks.math.columbia.edu/tag/04QX)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

universe u

/-- A ring with a faithfully flat Noetherian algebra is Noetherian. See also [EGA, 0 6.5.2]. -/
private theorem isNoetherianRing_of_faithfullyFlat {R : Type*} (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [IsNoetherianRing S] :
    IsNoetherianRing R :=
  Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := S)
    (isNoetherian_of_linearEquiv (Algebra.TensorProduct.rid R S S).symm.toLinearEquiv)

open Limits in
/-- An affine scheme with a jointly surjective family of étale morphisms from locally Noetherian
schemes is locally Noetherian. -/
private theorem isLocallyNoetherian_of_etale_of_isAffine {Z : Scheme.{u}} [IsAffine Z]
    {ι : Type*} (P : ι → Scheme.{u}) (h : ∀ i, P i ⟶ Z) [∀ i, Etale (h i)]
    [∀ i, IsLocallyNoetherian (P i)] (hsurj : ∀ z, ∃ i, z ∈ Set.range (h i)) :
    IsLocallyNoetherian Z := by
  let 𝒰 : Z.Cover (Scheme.precoverage (@Etale.{u})) :=
    { I₀ := ι, X := P, f := h
      mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).mpr ⟨hsurj, inferInstance⟩ }
  have : Scheme.JointlySurjective (Scheme.precoverage (@Etale.{u})) :=
    Scheme.instJointlySurjectivePrecoverage ..
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have : MorphismProperty.RespectsLeft (@Etale.{u}) (@IsOpenImmersion.{u}) :=
    ⟨fun _ _ _ _ ↦ inferInstance⟩
  have : QuasiCompactCover 𝒰.toPreZeroHypercover := .of_isOpenMap fun i ↦ (h i).isOpenMap
  obtain ⟨𝒱, φ, _, hφ⟩ := QuasiCompactCover.exists_hom.{_, u} 𝒰
  let Φ : ∐ (fun j ↦ Spec (𝒱.X j)) ⟶ Z := Sigma.desc 𝒱.f
  have (j : 𝒱.I₀) : Etale (𝒱.f j) := 𝒱.map_prop j
  have : Etale Φ := IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  have : Surjective Φ := Surjective.sigmaDesc_of_union_range_eq_univ 𝒱.cover.iUnion_range
  have : IsLocallyNoetherian (∐ fun j ↦ Spec (𝒱.X j)) :=
    (isLocallyNoetherian_iff_openCover (sigmaOpenCover fun j ↦ Spec (𝒱.X j))).mpr fun j ↦
      have := hφ j
      (isLocallyNoetherian_of_isOpenImmersion (φ.h₀ j) :)
  have hff := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine Φ).mp ⟨inferInstance,
    inferInstance⟩
  have : IsNoetherianRing Γ(∐ fun j ↦ Spec (𝒱.X j), ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  algebraize [Φ.appTop.hom]
  have : IsNoetherianRing Γ(Z, ⊤) := isNoetherianRing_of_faithfullyFlat Γ(∐ fun j ↦ Spec (𝒱.X j), ⊤)
  exact isLocallyNoetherian_of_isOpenImmersion Z.isoSpec.hom

/-- A scheme with a jointly surjective family of étale morphisms from locally Noetherian schemes is
locally Noetherian. -/
theorem isLocallyNoetherian_of_etale_jointlySurjective {Y : Scheme.{u}} {ι : Type*}
    {U : ι → Scheme.{u}} (g : ∀ i, U i ⟶ Y) [∀ i, Etale (g i)] [∀ i, IsLocallyNoetherian (U i)]
    (hsurj : ∀ y, ∃ i, y ∈ Set.range (g i)) : IsLocallyNoetherian Y := by
  rw [isLocallyNoetherian_iff_openCover Y.affineCover]
  intro j
  have (i : ι) : IsLocallyNoetherian (Limits.pullback (g i) (Y.affineCover.f j)) :=
    isLocallyNoetherian_of_isOpenImmersion (Limits.pullback.fst (g i) (Y.affineCover.f j))
  refine isLocallyNoetherian_of_etale_of_isAffine _
    (fun i ↦ Limits.pullback.snd (g i) (Y.affineCover.f j)) fun x ↦ ?_
  obtain ⟨i, u, hu⟩ := hsurj (Y.affineCover.f j x)
  obtain ⟨q, -, hq⟩ := Scheme.Pullback.exists_preimage_pullback (f := g i)
    (g := Y.affineCover.f j) u x hu
  exact ⟨i, q, hq⟩

end AlgebraicGeometry
