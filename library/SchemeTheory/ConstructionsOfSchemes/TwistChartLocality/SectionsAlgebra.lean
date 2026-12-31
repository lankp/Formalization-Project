/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/SectionsAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.RingTheory.RingHom.Surjective
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.BaseMap
public import SchemeTheory.ConstructionsOfSchemes.TwistAwayBridge.Basic

/-!
# The comparison on twists over a standard chart, in degree-zero localizations

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings. Over the standard open `D₊(f)`
of `Proj 𝒜` the comparison map of the `n`-th twists is the map

`𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎`,  `m / f ^ k ↦ ψ m / (ψ f) ^ k`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistChartLocality.awayLocMap` and
  `DCAG.AlgebraicGeometry.TwistChartLocality.awayModuleMap`: the maps `A[1/f] ⟶ B[1/ψ f]` induced by
  `ψ`, on the localized ring and on the localized module.
* `DCAG.AlgebraicGeometry.TwistChartLocality.twistDegreeZeroMap`: The additive map `𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ
  f₎` that applies `ψ` to numerator and denominator.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.awayModuleMap_mem`: The map on localized modules maps
  `𝒜(t)₍f₎` into `ℬ(t)₍ψ f₎`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.TwistAwayBridge

namespace DCAG.AlgebraicGeometry.TwistChartLocality

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The algebraic map `𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎` -/

/-- The map `A[1/f] ⟶ B[1/ψ f]` of localizations induced by `ψ`. -/
def awayLocMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) :
    Localization.Away f →+* Localization.Away (ψ f) :=
  Localization.awayMap (ψ : A →+* B) f

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map on ordinary localizations applies `ψ` to a numerator and a denominator. -/
theorem awayLocMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (f x : A) (s : Submonoid.powers f)
    (hs : ψ (s : A) ∈ Submonoid.powers (ψ f)) :
    awayLocMap 𝒜 ℬ ψ f (Localization.mk x s) =
      Localization.mk (ψ x) ⟨ψ (s : A), hs⟩ := by
  change Localization.awayMap (ψ : A →+* B) f (Localization.mk x s) = _
  rw [Localization.mk_eq_mk', Localization.mk_eq_mk', Localization.awayMap,
    IsLocalization.Away.map, IsLocalization.map_mk']
  rfl

/-- The map `𝒜₍f₎ ⟶ ℬ₍ψ f₎` is the restriction of `awayLocMap`. -/
theorem val_awayLocMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (r : Away 𝒜 f) :
    (HomogeneousLocalization.Away.map ψ f r).val = awayLocMap 𝒜 ℬ ψ f r.val := by
  obtain ⟨r, rfl⟩ := HomogeneousLocalization.mk_surjective r
  change _ = Localization.awayMap (ψ : A →+* B) f _
  rw [HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', Localization.mk_eq_mk', Localization.awayMap,
    IsLocalization.Away.map, IsLocalization.map_mk']
  rfl

/-- The map `A[1/f] ⟶ B[1/ψ f]` of localizations induced by `ψ`, for the rings as modules over
themselves. -/
def awayModuleMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) :
    LocalizedModule.Away f A →+ LocalizedModule.Away (ψ f) B :=
  (localizedAwayEquiv (ψ f)).symm.toAddEquiv.toAddMonoidHom.comp
    ((awayLocMap 𝒜 ℬ ψ f).toAddMonoidHom.comp
      (localizedAwayEquiv f).toAddEquiv.toAddMonoidHom)

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The comparison of a localized module with the localized ring sends a fraction back to the same
fraction. -/
theorem localizedAwayEquiv_symm_mk (f x : A) (s : Submonoid.powers f) :
    (localizedAwayEquiv f).symm (Localization.mk x s) = LocalizedModule.mk x s :=
  (localizedAwayEquiv f).injective
    (by rw [LinearEquiv.apply_symm_apply, localizedAwayEquiv_mk])

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map on localized modules applies `ψ` to a numerator and a denominator. -/
theorem awayModuleMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (f x : A) (s : Submonoid.powers f)
    (hs : ψ (s : A) ∈ Submonoid.powers (ψ f)) :
    awayModuleMap 𝒜 ℬ ψ f (LocalizedModule.mk x s) =
      LocalizedModule.mk (ψ x) ⟨ψ (s : A), hs⟩ := by
  change (localizedAwayEquiv (ψ f)).symm (awayLocMap 𝒜 ℬ ψ f
    (localizedAwayEquiv f (LocalizedModule.mk x s))) = _
  rw [localizedAwayEquiv_mk, awayLocMap_mk 𝒜 ℬ ψ f x s hs, localizedAwayEquiv_symm_mk]

/-- The map on localized modules is semilinear over `𝒜₍f₎ ⟶ ℬ₍ψ f₎`. -/
theorem awayModuleMap_smul_val (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (r : Away 𝒜 f)
    (z : LocalizedModule.Away f A) :
    awayModuleMap 𝒜 ℬ ψ f (r.val • z) =
      (HomogeneousLocalization.Away.map ψ f r).val • awayModuleMap 𝒜 ℬ ψ f z := by
  change (localizedAwayEquiv (ψ f)).symm (awayLocMap 𝒜 ℬ ψ f
    (localizedAwayEquiv f (r.val • z))) = _
  rw [map_smul, smul_eq_mul, map_mul, ← val_awayLocMap, ← smul_eq_mul]
  exact map_smul ..

/-- The map on localized modules maps `𝒜(t)₍f₎` into `ℬ(t)₍ψ f₎`. -/
theorem awayModuleMap_mem (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (t : ℤ)
    {z : LocalizedModule.Away (R := A) f A}
    (hz : z ∈ GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f) :
    awayModuleMap 𝒜 ℬ ψ f z ∈
      GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ t) (ψ f) := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨e, k, hfe, x, hx, rfl⟩ := hw
      rw [awayModuleMap_mk 𝒜 ℬ ψ f x _ (by rw [map_pow]; exact ⟨k, rfl⟩)]
      refine Submodule.subset_span ⟨e, k, mem_of_mem 𝒜 ℬ ψ hfe, ψ x,
        map_mem_twistGrading 𝒜 ℬ ψ t _ hx, ?_⟩
      exact congrArg (LocalizedModule.mk (ψ x)) (Subtype.ext (map_pow ψ f k))
  | zero => simpa only [map_zero] using Submodule.zero_mem _
  | add a b _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul r a _ ha =>
      change awayModuleMap 𝒜 ℬ ψ f (r.val • a) ∈ _
      rw [awayModuleMap_smul_val]
      exact Submodule.smul_mem _ (HomogeneousLocalization.Away.map ψ f r) ha

/-- The additive map `𝒜(n)₍f₎ ⟶ ℬ(n)₍ψ f₎` that applies `ψ` to numerator and denominator. -/
def twistDegreeZeroMap (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (t : ℤ) :
    GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f →+
      GradedModuleDegreeZeroLocalization ℬ (twistGrading (S := B) ℬ t) (ψ f) where
  toFun z := ⟨awayModuleMap 𝒜 ℬ ψ f z.1, awayModuleMap_mem 𝒜 ℬ ψ f t z.2⟩
  map_zero' := Subtype.ext (map_zero (awayModuleMap 𝒜 ℬ ψ f))
  map_add' a b := Subtype.ext (map_add (awayModuleMap 𝒜 ℬ ψ f) a.1 b.1)

/-- The algebraic map is semilinear over the ring homomorphism `𝒜₍f₎ ⟶ ℬ₍ψ f₎`. -/
theorem twistDegreeZeroMap_smul (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (t : ℤ) (r : Away 𝒜 f)
    (z : GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := A) 𝒜 t) f) :
    twistDegreeZeroMap 𝒜 ℬ ψ f t (r • z) =
      HomogeneousLocalization.Away.map ψ f r • twistDegreeZeroMap 𝒜 ℬ ψ f t z :=
  Subtype.ext (awayModuleMap_smul_val 𝒜 ℬ ψ f r z.1)

/-- `twistDegreeZeroMap` sends `m / f ^ k` to `ψ m / (ψ f) ^ k`. -/
theorem twistDegreeZeroMap_degreeZeroFraction (ψ : 𝒜 →+*ᵍ ℬ) {f : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (t : ℤ) (k : ℕ) (m : A)
    (hm : m ∈ twistGrading (S := A) 𝒜 t (k • (d : ℤ))) :
    twistDegreeZeroMap 𝒜 ℬ ψ f t
        (degreeZeroFraction 𝒜 (twistGrading (S := A) 𝒜 t) hf k m hm) =
      degreeZeroFraction ℬ (twistGrading (S := B) ℬ t) (mem_of_mem 𝒜 ℬ ψ hf) k (ψ m)
        (map_mem_twistGrading 𝒜 ℬ ψ t _ hm) := by
  refine Subtype.ext ?_
  change awayModuleMap 𝒜 ℬ ψ f (LocalizedModule.mk m ⟨f ^ k, ⟨k, rfl⟩⟩) = _
  rw [awayModuleMap_mk 𝒜 ℬ ψ f m _ (by rw [map_pow]; exact ⟨k, rfl⟩)]
  exact congrArg (LocalizedModule.mk (ψ m)) (Subtype.ext (map_pow ψ f k))

end DCAG.AlgebraicGeometry.TwistChartLocality
