/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/NilpotentRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; proofs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Nilpotent
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.ExtensionByZero

/-!
# Powers of a section whose nonvanishing locus misses a subscheme

Let `L` be an invertible sheaf on a quasi-compact scheme `X` and let `i : Z ⟶ X` be a quasi-compact
morphism. If the nonvanishing locus of a section `s` of a power of `L` misses the image of `i`, then
the restriction of a power of `s` to `Z` is zero.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_unit_app_eval_sectionPow'_eq_zero_of_isCompact`: the high
  powers of `s` vanish on `Z` over an open with a generator of the sheaf and quasi-compact preimage.
* `AlgebraicGeometry.Scheme.Modules.exists_unit_app_eval_sectionPow'_eq_zero`: a power of `s`
  vanishes on `Z`.

## References

* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

variable {X : Scheme.{u}} (L : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L] {Z : Scheme.{u}} (i : Z ⟶ X)

local notation "Lpow[" n "]" => tensorPowerModule' L ((n : ℕ) : ℤ)

/-- Let `s` be a section of `L ^ n` whose nonvanishing locus misses the image of `i : Z ⟶ X`, and
let `U` be an open of `X` with quasi-compact preimage in `Z` on which `L ^ n` has a generator. Then
all sufficiently high powers of `s` over `U` vanish on `Z`. -/
theorem exists_unit_app_eval_sectionPow'_eq_zero_of_isCompact {n : ℕ} (s : Lpow[n].sections)
    {U : X.Opens} (hU : IsCompact ((i ⁻¹ᵁ U : Z.Opens) : Set Z))
    (g : GeneratorSections X.toRingedSpace Lpow[n] U)
    (hs : ∀ z : Z, i.base z ∉ nonvanishingLocus Lpow[n] s) :
    ∃ N : ℕ, ∀ k, N ≤ k →
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Lpow[n * k]).app U
        ((sectionPow' L s k).eval (op U)) = 0 := by
  obtain ⟨a, ha⟩ := (DCAG.AffineClosedUnion.bijective_smul_generator g).surjective (s.eval (op U))
  have hnil : IsNilpotent (i.app U a) := by
    refine (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU _).mpr ?_
    rw [← Scheme.preimage_basicOpen,
      show X.basicOpen a = _ from basicOpen_eq_inf_nonvanishingOpen_of_generator L s g a ha.symm]
    exact le_antisymm (fun z hz ↦ absurd hz.1 (hs z)) bot_le
  obtain ⟨N, hN⟩ := hnil
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk' : i.app U (a ^ k) = 0 := by rw [map_pow, pow_eq_zero_of_le hk hN]
  have hev : (sectionPow' L s k).eval (op U) = a ^ k • sectionPowOver L (op U) g.val k := by
    rw [eval_sectionPow', ← ha, sectionPowOver_smul]
  exact (congrArg _ hev).trans
    (DCAG.AffineClosedUnion.pullbackUnit_smul_eq_zero i _ hk' (sectionPowOver L (op U) g.val k))

/-- Every point of `X` has an open neighborhood on which `L` has a generator and whose preimage
under the quasi-compact morphism `i` is quasi-compact. -/
private theorem exists_isCompact_preimage_nonempty_generatorSections [QuasiCompact i] (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsCompact ((i ⁻¹ᵁ V : Z.Opens) : Set Z) ∧
      Nonempty (GeneratorSections X.toRingedSpace L V) := by
  have := isInvertible_of_tensorInvertible L
  obtain ⟨V, hx, -, hV⟩ := DCAG.AffineClosedUnion.exists_isAffineOpen_nonempty_generatorSections L
    (V := ⊤) (x := x) trivial
  exact ⟨V.1, hx, i.isCompact_preimage V.2.isCompact, hV⟩

/-- If the nonvanishing locus of a section `s` of `L ^ n` on a quasi-compact scheme misses the image
of a quasi-compact morphism `i : Z ⟶ X`, then a power of `s` vanishes on `Z`. -/
theorem exists_unit_app_eval_sectionPow'_eq_zero [CompactSpace X] [QuasiCompact i] {n : ℕ}
    (s : Lpow[n].sections) (hs : ∀ z : Z, i.base z ∉ nonvanishingLocus Lpow[n] s) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ V : X.Opens,
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Lpow[n * N]).app V
        ((sectionPow' L s N).eval (op V)) = 0 := by
  choose V hxV hVc hVgen using exists_isCompact_preimage_nonempty_generatorSections L i
  choose N hN using fun x ↦ exists_unit_app_eval_sectionPow'_eq_zero_of_isCompact L i s (hVc x)
    (tensorPowerGenerator L (hVgen x).some n) hs
  obtain ⟨σ, hσ⟩ := (CompactSpace.isCompact_univ (X := X)).elim_finite_subcover
    (fun x : X ↦ (V x : Set X)) (fun x ↦ (V x).isOpen)
    (fun y _ ↦ Set.mem_iUnion.2 ⟨y, hxV y⟩)
  refine ⟨max 1 (σ.sup N), le_max_left _ _, fun W ↦ ?_⟩
  refine eval_eq_zero_of_iSup_eq_top (PresheafOfModules.sectionsMap
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      Lpow[n * max 1 (σ.sup N)]).val (sectionPow' L s (max 1 (σ.sup N))))
    (fun j : (σ : Set X) ↦ V j.1) (top_le_iff.1 fun y _ ↦ Opens.mem_iSup.2 ?_) (fun j ↦ ?_) W
  · obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (hσ (Set.mem_univ y))
    exact ⟨⟨x, hx⟩, hy⟩
  · exact hN j.1 _ ((Finset.le_sup j.2).trans (le_max_right _ _))

end AlgebraicGeometry.Scheme.Modules
