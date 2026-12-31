/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/FiniteLocalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Support
public import Preliminaries.Topology.Dimension.OpenGeneralizingMap

/-!
# The local dimension at a point that is a whole fibre of a closed map

## Main results

* `Topology.topologicalKrullDimAt_eq_of_isClosedMap_of_specializes_injective`: let `f : X → Y` be a
  continuous closed surjection that identifies no two points one of which specializes to the other.
  If `f ⁻¹' {f x} = {x}`, then `dim_x X = dim_{f x} Y`.
* `Module.annihilator_eq_comap_annihilator`, `Module.comap_mem_support`: for an algebra `R → S` and
  an `S`-module `M`, the annihilator over `R` is the preimage of that over `S`, and
  `Spec S → Spec R` maps the support over `S` to that over `R`.

## References

* [Stacks Project, Tag 00OK](https://stacks.math.columbia.edu/tag/00OK)
* [Stacks Project, Tag 02JF](https://stacks.math.columbia.edu/tag/02JF)
-/

@[expose] public section

open TopologicalSpace

namespace Topology

/-- For a continuous closed surjection, `dim_{f x} Y ≤ dim_x X` if `x` is the only point of its
fibre. -/
private lemma topologicalKrullDimAt_le_of_isClosedMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [QuasiSober X] [QuasiSober Y]
    [T0Space Y] (f : X → Y) (hcont : Continuous f) (hclosed : IsClosedMap f)
    (hsurj : Function.Surjective f)
    (x : X) (hfib : f ⁻¹' {f x} = {x}) :
    topologicalKrullDimAt Y (f x) ≤ topologicalKrullDimAt X x := by
  refine le_iInf fun ⟨A, hxA, hA⟩ ↦ ?_
  have hV : IsOpen (f '' Aᶜ)ᶜ := (hclosed _ (isClosed_compl_iff.mpr hA)).isOpen_compl
  have hxV : f x ∈ (f '' Aᶜ)ᶜ := by
    rintro ⟨w, hw, hfw⟩
    exact hw ((hfib.subset hfw : w = x) ▸ hxA)
  have hpre : f ⁻¹' (f '' Aᶜ)ᶜ ⊆ A := fun z hz ↦ not_not.mp fun hzA ↦ hz ⟨z, hzA, rfl⟩
  have : QuasiSober ↥(f '' Aᶜ)ᶜ := hV.isOpenEmbedding_subtypeVal.quasiSober
  have : QuasiSober ↥(f ⁻¹' (f '' Aᶜ)ᶜ) := (hV.preimage hcont).isOpenEmbedding_subtypeVal.quasiSober
  refine (iInf_le _ (⟨_, hxV, hV⟩ : {B : Set Y // f x ∈ B ∧ IsOpen B})).trans
    ((topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      (Subtype.map f fun _ hz ↦ hz) (hcont.subtype_map _) (fun b ↦ ?_)
      (Or.inl fun z b hzb ↦ ?_)).trans
        (IsEmbedding.inclusion hpre).isInducing.topologicalKrullDim_le)
  · obtain ⟨z, hz⟩ := hsurj b.1
    exact ⟨⟨z, hz ▸ b.2⟩, Subtype.ext hz⟩
  · obtain ⟨w, hzw, hfw⟩ := hclosed.specializingMap ((subtype_specializes_iff _ _).mp hzb)
    exact ⟨⟨w, hfw ▸ b.2⟩, (subtype_specializes_iff _ _).2 hzw, Subtype.ext hfw⟩

/-- A continuous closed surjection from a sober space to a sober Kolmogorov space that identifies no
two points one of which specializes to the other preserves the local Krull dimension at a point that
is the only one of its fibre. -/
theorem topologicalKrullDimAt_eq_of_isClosedMap_of_specializes_injective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [QuasiSober Y] [T0Space Y]
    (f : X → Y) (hcont : Continuous f) (hclosed : IsClosedMap f)
    (hsurj : Function.Surjective f)
    (hinj : ∀ ⦃x y : X⦄, x ⤳ y → f x = f y → x = y)
    (x : X) (hfib : f ⁻¹' {f x} = {x}) :
    topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) := by
  refine le_antisymm (le_iInf fun ⟨B, hxB, hB⟩ ↦ ?_)
    (topologicalKrullDimAt_le_of_isClosedMap f hcont hclosed hsurj x hfib)
  have hA := hB.preimage hcont
  have : QuasiSober ↥(f ⁻¹' B) := hA.isOpenEmbedding_subtypeVal.quasiSober
  exact (iInf_le _ (⟨f ⁻¹' B, hxB, hA⟩ : {A : Set X // x ∈ A ∧ IsOpen A})).trans
    (topologicalKrullDim_le_of_injOn_specializes (Subtype.map f fun _ hz ↦ hz)
      (hcont.subtype_map _) fun z w hzw hEq ↦ Subtype.ext
        (hinj ((subtype_specializes_iff z w).mp hzw) (congrArg Subtype.val hEq)))

end Topology

namespace Module

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
  [Module R M] [Module S M] [IsScalarTower R S M]

/-- Let `R → S` be an algebra and `M` an `S`-module. The annihilator of `M` over `R` is the preimage
of its annihilator over `S`. -/
theorem annihilator_eq_comap_annihilator :
    Module.annihilator R M = (Module.annihilator S M).comap (algebraMap R S) := by
  ext a
  simp [Module.mem_annihilator]

/-- Let `R → S` be an algebra and `M` a module that is finite over both.  A prime in the support of
`M` over `S` lies over one in the support of `M` over `R`. -/
theorem comap_mem_support [Module.Finite R M] [Module.Finite S M] {p : PrimeSpectrum S}
    (hp : p ∈ Module.support S M) :
    PrimeSpectrum.comap (algebraMap R S) p ∈ Module.support R M := by
  rw [Module.mem_support_iff_of_finite] at hp ⊢
  rw [PrimeSpectrum.comap_asIdeal, annihilator_eq_comap_annihilator (S := S) (M := M)]
  exact Ideal.comap_mono hp

end Module

end
