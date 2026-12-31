/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/Spreading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
public import SchemeTheory.MoreOnMorphisms.RegularIdealSheaf.AffineZeroScheme

/-!
# Spreading out a regular sequence of germs to a quasi-regular immersion

## Main results

* `DCAG.AlgebraicGeometry.exists_mem_isQuasiRegularImmersion_of_isRegular_germ`: if the germs at `z`
  of global sections of a locally Noetherian scheme form a regular sequence, then near `z` their
  zero scheme is quasi-regularly immersed.

## References

* [Stacks Project, Lemma 31.21.8 (Tag 063I)](https://stacks.math.columbia.edu/tag/063I)
* [Stacks Project, Lemma 10.69.4 (Tag 061Q)](https://stacks.math.columbia.edu/tag/061Q)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry RingTheory.Sequence
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

/-- A weakly regular sequence is quasi-regular. -/
theorem isQuasiRegular_of_isWeaklyRegular {R : Type*} [CommRing R] (l : List R)
    (h : IsWeaklyRegular R l) : IsQuasiRegular R l := by
  simpa using RegularIdealSheaf.isQuasiRegular_ofFn_of_isWeaklyRegular
    (fun i : Fin l.length ↦ l[i]) (by simpa using h)

/-- Let `W` be an affine open of a locally Noetherian scheme and `z ∈ W`. If the germs at `z` of
global sections form a quasi-regular sequence, then so do their restrictions to a standard open
neighbourhood of `z` in `W`. -/
private theorem exists_basicOpen_isQuasiRegular_map {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (b : List Γ(Z, ⊤)) (z : Z) {W : Z.Opens} (hW : IsAffineOpen W) (hzW : z ∈ W)
    (hb : IsQuasiRegular (Z.presheaf.stalk z) (b.map (Z.presheaf.germ ⊤ z trivial).hom)) :
    ∃ g : Γ(Z, W), z ∈ Z.basicOpen g ∧ IsQuasiRegular Γ((Z.basicOpen g).toScheme, ⊤)
      (b.map (Z.basicOpen g).ι.appTop.hom) := by
  have : IsNoetherianRing Γ(Z, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let ρ := (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
  let p := (hW.primeIdealOf ⟨z, hzW⟩).asIdeal
  let := Z.presheaf.algebra_section_stalk (⟨z, hzW⟩ : W)
  have : IsLocalization.AtPrime (Z.presheaf.stalk z) p := hW.isLocalization_stalk ⟨z, hzW⟩
  have hgerm : (algebraMap Γ(Z, W) (Z.presheaf.stalk z)) ∘ ρ =
      (Z.presheaf.germ ⊤ z trivial).hom :=
    funext (Z.presheaf.germ_res_apply (homOfLE (le_top : W ≤ ⊤)) z hzW)
  obtain ⟨g, hg, hqr⟩ :=
    RingTheory.Sequence.exists_notMem_isQuasiRegular_away_of_isQuasiRegular_atPrime p (b.map ρ)
      (Z.presheaf.stalk z) (Z.presheaf.stalk z) (Algebra.linearMap Γ(Z, W) (Z.presheaf.stalk z))
      (by rwa [List.map_map, hgerm])
  have hle : (Z.basicOpen g).ι ''ᵁ ⊤ ≤ W := (Z.basicOpen g).ι_image_top.trans_le (Z.basicOpen_le g)
  let : Algebra Γ(Z, W) Γ((Z.basicOpen g).toScheme, ⊤) :=
    (Z.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have : IsLocalization.Away g Γ((Z.basicOpen g).toScheme, ⊤) :=
    hW.isLocalization_of_eq_basicOpen g (homOfLE hle) (Scheme.Opens.ι_image_top _)
  have hres : (algebraMap Γ(Z, W) Γ((Z.basicOpen g).toScheme, ⊤)) ∘ ρ =
      (Z.basicOpen g).ι.appTop.hom :=
    funext fun y ↦ congr($(Z.presheaf.map_comp (homOfLE le_top).op (homOfLE hle).op) y).symm
  have h := hqr Γ((Z.basicOpen g).toScheme, ⊤) Γ((Z.basicOpen g).toScheme, ⊤)
    (Algebra.linearMap Γ(Z, W) Γ((Z.basicOpen g).toScheme, ⊤))
  rw [List.map_map, hres] at h
  refine ⟨g, (Z.mem_basicOpen g z hzW).mpr ?_, h⟩
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Z.presheaf.stalk z) p g).mpr hg

/-- On a locally Noetherian scheme, if the germs at `z` of a list `b` of global sections form a
regular sequence, then on some open neighbourhood of `z` the zero scheme of `b` is a quasi-regular
immersion. -/
theorem exists_mem_isQuasiRegularImmersion_of_isRegular_germ {Z : Scheme.{u}}
    (hN : IsLocallyNoetherian Z) (b : List Γ(Z, ⊤)) (z : Z)
    (hreg : IsRegular (Z.presheaf.stalk z) (b.map (Z.presheaf.germ ⊤ z trivial).hom)) :
    ∃ V : Z.Opens, z ∈ V ∧ IsQuasiRegularImmersion
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.ofList b)).comap V.ι).subschemeι := by
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  obtain ⟨g, hz, hg⟩ := exists_basicOpen_isQuasiRegular_map b z hW hzW
    (isQuasiRegular_of_isWeaklyRegular _ hreg.toIsWeaklyRegular)
  exact ⟨Z.basicOpen g, hz, isQuasiRegularImmersion_comap_ofIdealTop_of_isQuasiRegular b _
    (hW.basicOpen g) hg⟩

end DCAG.AlgebraicGeometry
