/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/PositivityDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import SchemeTheory.Divisors.InvertibleSheafGeneral
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.NumericalIntersections.DivisorFirstDifference

/-!
# A positive power of an ample module is the sheaf of a nonempty effective Cartier divisor

On an integral scheme `W`, proper over a field and of positive dimension, with an ample
invertible module `𝓜`, there are an `n ≥ 1` and a nonempty effective Cartier divisor `D ⊂ W` with
`𝓜^{⊗ n} ≅ 𝒪_W(D)`. This is a step of the proof of [Stacks, Tag 0BEV].

The divisor is the zero scheme of a global section `s` of `𝓜^{⊗ n}` whose nonvanishing locus `W_s`
is affine and nonempty ([Stacks, Tag 09NV], [Stacks, Tag 02OR] (4) and [Stacks, Tag 01X0] (2)). It
is nonempty because otherwise `W = W_s` would be affine and proper over a field, hence of dimension
zero.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_le_zero_of_isAffine_of_isProper`: an affine scheme which
  is proper over a field has dimension at most zero.
* `AlgebraicGeometry.exists_effectiveCartierDivisor_tensorPower_of_isAmple`: a positive power of
  an ample invertible module is the sheaf of a nonempty effective Cartier divisor.

## References

* [Stacks Project, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- An affine scheme which is proper over a field has Krull dimension at most zero. -/
theorem topologicalKrullDim_le_zero_of_isAffine_of_isProper (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [IsAffine X] :
    topologicalKrullDim X ≤ 0 := by
  have : IsFinite f :=
    (IsFinite.iff_isProper_and_isAffineHom (f := f)).2 ⟨inferInstance, inferInstance⟩
  have : IsLocallyArtinian X := IsLocallyArtinian.of_locallyQuasiFinite f
  exact topologicalKrullDim_zero_of_discreteTopology X

/-- On a scheme of positive dimension proper over a field, a section with empty zero scheme and
affine nonvanishing open does not exist: the zero scheme of a nonzero section `s` of `ℳ^{⊗ n}` on an
integral scheme is nonempty if `W_s` is affine. -/
private theorem nonempty_zeroScheme_of_isAffineOpen (k : Type u) [Field k] {W : Scheme.{u}}
    (g : W ⟶ Spec (.of k)) [IsProper g] [IsIntegral W]
    (hdim : 0 < topologicalKrullDim W) (M : W.Modules) [DCAG.Ample.IsInvertibleModule W M] (n : ℕ)
    [DCAG.SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property
      (DCAG.Ample.tensorPowModule W M (n : ℤ))]
    (s : Γ(DCAG.Ample.tensorPowModule W M (n : ℤ), ⊤)) (hs : s ≠ 0)
    (haff : IsAffineOpen (DCAG.AmpleTheory.powNonvanishingOpen W M n s)) :
    Nonempty (zeroScheme W (DCAG.Ample.tensorPowModule W M (n : ℤ)) s).subscheme := by
  by_contra hcon
  have := not_nonempty_iff.mp hcon
  have hsupp : (zeroScheme W (DCAG.Ample.tensorPowModule W M (n : ℤ)) s).supportSet = ∅ :=
    (Scheme.IdealSheafData.range_subschemeι
      (zeroScheme W (DCAG.Ample.tensorPowModule W M (n : ℤ)) s)).symm.trans (Set.range_eq_empty _)
  set σ := DCAG.SheafOfModules.sectionsOfTop (DCAG.Ample.tensorPowModule W M (n : ℤ)) s
  have hσ : σ.eval (op ⊤) = s := DCAG.SheafOfModules.sectionsOfTop_eval_top _ s
  have hcompl := nonvanishingLocus_eq_compl_supportSet_zeroScheme
    (DCAG.Ample.tensorPowModule W M (n : ℤ)) σ (by rwa [hσ])
  rw [hσ, hsupp, Set.compl_empty] at hcompl
  have huniv : DCAG.Ample.nonvanishingLocus (DCAG.Ample.tensorPowModule W M (n : ℤ)) s =
      (Set.univ : Set W) := by
    rw [← hσ, ← DCAG.AmplePredicateBridge.coe_nonvanishingOpen_eval W _ σ]
    exact hcompl
  have htop : DCAG.AmpleTheory.powNonvanishingOpen W M n s = (⊤ : W.Opens) :=
    Opens.ext ((DCAG.AmpleTheory.coe_powNonvanishingOpen W M n s).trans huniv)
  have : IsAffine (⊤ : W.Opens).toScheme := htop ▸ haff
  have : IsAffine W := IsAffine.of_isIso W.topIso.inv
  exact hdim.not_ge (topologicalKrullDim_le_zero_of_isAffine_of_isProper k g)

/-- Let `W` be an integral scheme, proper over a field and of positive dimension, and let `𝓜` be an
ample invertible module on `W`. Then there are an `n ≥ 1` and a nonempty effective Cartier divisor
`D ⊂ W` with `𝓜^{⊗ n} ≅ 𝒪_W(D)`. -/
theorem exists_effectiveCartierDivisor_tensorPower_of_isAmple (k : Type u) [Field k]
    {W : Scheme.{u}} (g : W ⟶ Spec (.of k)) [IsProper g] [IsIntegral W]
    (hdim : 0 < topologicalKrullDim W) (M : W.Modules)
    [DCAG.Ample.IsInvertibleModule W M] (hM : Scheme.Modules.IsAmple W M) :
    ∃ (n : ℕ) (D : W.IdealSheafData), 1 ≤ n ∧
      DCAG.Divisors.IsEffectiveCartierDivisor D ∧ Nonempty D.subscheme ∧
      Nonempty (Scheme.Modules.tensorPowerModules M (n : ℤ) ≅
        DCAG.Divisors.invertibleSheaf D) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace g
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨n, hn, s, haff, hTs, -⟩ :=
    DCAG.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite M
      (DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple W M hM)
      (Set.finite_singleton x) ⊤ (fun _ _ ↦ trivial)
  have : DCAG.SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property
      (DCAG.Ample.tensorPowModule W M (n : ℤ)) :=
    InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _
  have hx : x ∈ DCAG.Ample.nonvanishingLocus (DCAG.Ample.tensorPowModule W M (n : ℤ)) s :=
    (DCAG.AmpleTheory.coe_powNonvanishingOpen W M n s) ▸ hTs rfl
  have hs : s ≠ 0 := by
    rintro rfl
    rw [DCAG.Ample.mem_nonvanishingLocus_iff] at hx
    exact hx (by simp)
  have hσ := DCAG.SheafOfModules.sectionsOfTop_eval_top
    (DCAG.Ample.tensorPowModule W M (n : ℤ)) s
  have hreg := isRegularSection_of_eval_top_ne_zero _
    (DCAG.SheafOfModules.sectionsOfTop (DCAG.Ample.tensorPowModule W M (n : ℤ)) s) (by rwa [hσ])
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme W _ _ hreg).exists
  rw [hσ] at e
  refine ⟨n, zeroScheme W (DCAG.Ample.tensorPowModule W M (n : ℤ)) s, hn, ?_,
    nonempty_zeroScheme_of_isAffineOpen k g hdim M n s hs haff,
    ⟨(DCAG.PowerFamilyBridge.invertibleTensorPowerModuleIso W M (n : ℤ)).trans e.symm⟩⟩
  exact hσ ▸ (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection W _ _).2 hreg

end AlgebraicGeometry
