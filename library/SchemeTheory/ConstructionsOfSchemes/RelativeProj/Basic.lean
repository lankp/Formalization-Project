/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.MapDomain

/-!
# Quasi-coherent graded algebras on a scheme, by their sections over affine opens

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProj.GradedAlgebra`: a quasi-coherent graded algebra on `S`, given
  by its graded rings of sections over the affine opens.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProj.exists_mem_graded_mul_pow`: if a graded ring map `ψ : 𝒜 → ℬ`
  is the localization at `g` of degree zero, every homogeneous element of `ℬ` is, up to a power of
  `ψ g`, the image of one of the same degree.
* `DCAG.AlgebraicGeometry.RelativeProj.mapDomain_eq_top_of_isLocalizationAway`: such a map induces a
  morphism on all of `Proj ℬ`.

## Implementation notes

The affine opens are the elements of `AlgebraicGeometry.Scheme.AffineZariskiSite`, but
restriction maps are given for all inclusions, not only for basic opens.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjShared

namespace DCAG.AlgebraicGeometry.RelativeProj

universe u w w'

/-- A quasi-coherent commutative graded algebra on `S` ([Stacks, Tag 01NN]), given by its graded
rings of sections over the affine opens.  Quasi-coherence is the field `isLocalization`. -/
structure GradedAlgebra (S : Scheme.{u}) where
  /-- The ring of sections of the algebra over an affine open of the base. -/
  ring : S.AffineZariskiSite → CommRingCat.{u}
  /-- The grading of the ring of sections over an affine open. -/
  grading (U : S.AffineZariskiSite) : ℕ → AddSubgroup (ring U)
  /-- The grading makes the sections over an affine open a graded ring. -/
  gradedRing (U : S.AffineZariskiSite) : GradedRing (grading U)
  /-- The structure morphism from the sections of `𝒪_S` over an affine open. -/
  str (U : S.AffineZariskiSite) : Γ(S, U.toOpens) ⟶ ring U
  /-- The structure morphism lands in degree `0`. -/
  str_mem (U : S.AffineZariskiSite) (r : Γ(S, U.toOpens)) : str U r ∈ grading U 0
  /-- Restriction of sections along an inclusion of affine opens, as a graded ring map. -/
  res {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens) : grading V →+*ᵍ grading U
  /-- Restriction along the identity is the identity. -/
  res_id (U : S.AffineZariskiSite) : res (le_refl U.toOpens) = GradedRingHom.id (grading U)
  /-- Restriction is functorial. -/
  res_comp {U V W : S.AffineZariskiSite} (hUV : U.toOpens ≤ V.toOpens)
      (hVW : V.toOpens ≤ W.toOpens) :
    res (hUV.trans hVW) = (res hUV).comp (res hVW)
  /-- Restriction is compatible with the structure morphism. -/
  res_str {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens) (r : Γ(S, V.toOpens)) :
    res h (str V r) = str U (S.presheaf.map (homOfLE h).op r)
  /-- Quasi-coherence: the sections over a basic open `D(f) ⊆ U` are the localization of the
  sections over `U` away from the image of `f` under the structure morphism. -/
  isLocalization (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens)) :
    letI : Algebra (ring U) (ring (U.basicOpen f)) :=
      (res (S.basicOpen_le f)).toRingHom.toAlgebra
    IsLocalization.Away (str U f) (ring (U.basicOpen f))

namespace GradedAlgebra

variable {S : Scheme.{u}} (𝒜 : GradedAlgebra S)

/-- The ring of sections over an affine open is graded. -/
instance instGradedRing (U : S.AffineZariskiSite) : GradedRing (𝒜.grading U) :=
  𝒜.gradedRing U

/-- The ring of sections over an affine open `U`, as an algebra over that over `V ⊇ U`.  It is an
`abbrev`, to agree with the algebra structure in the field `isLocalization`. -/
abbrev algebra {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens) :
    Algebra (𝒜.ring V) (𝒜.ring U) :=
  (𝒜.res h).toRingHom.toAlgebra

/-- The algebra map of `𝒜.algebra h` is the restriction map `𝒜.res h`. -/
theorem algebraMap_eq {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens) :
    letI := 𝒜.algebra h
    (algebraMap (𝒜.ring V) (𝒜.ring U) : 𝒜.ring V →+* 𝒜.ring U) = (𝒜.res h).toRingHom :=
  rfl

end GradedAlgebra

section Away

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- If `ψ : 𝒜 → ℬ` is the localization at `g`, then `ψ g` is a unit. -/
theorem isUnit_of_isLocalizationAway (ψ : 𝒜 →+*ᵍ ℬ) (g : A) [Algebra A B]
    (halg : (algebraMap A B : A →+* B) = ψ.toRingHom) [IsLocalization.Away g B] :
    IsUnit (ψ g) := by
  have := IsLocalization.map_units (M := Submonoid.powers g) B ⟨g, Submonoid.mem_powers g⟩
  rwa [show (algebraMap A B) g = ψ g from RingHom.congr_fun halg g] at this

/-- If `ψ : 𝒜 → ℬ` is the localization at an element `g` of degree zero and `b` has degree `n`, then
`b * (ψ g)ᵏ` is the image of an element of degree `n`, for some `k`. -/
theorem exists_mem_graded_mul_pow (ψ : 𝒜 →+*ᵍ ℬ) {g : A} (hg : g ∈ 𝒜 0) [Algebra A B]
    (halg : (algebraMap A B : A →+* B) = ψ.toRingHom) [IsLocalization.Away g B] {n : ℕ} {b : B}
    (hb : b ∈ ℬ n) : ∃ (a : A) (k : ℕ), a ∈ 𝒜 n ∧ ψ a = b * ψ g ^ k := by
  obtain ⟨⟨a', m⟩, hm⟩ := IsLocalization.surj (M := Submonoid.powers g) b
  obtain ⟨k, hk⟩ := m.2
  have hmap : ∀ x : A, (algebraMap A B) x = ψ x := RingHom.congr_fun halg
  have hgk : b * ψ g ^ k = ψ a' := by
    rw [← map_pow, ← hmap, ← hmap]
    simpa [hk] using hm
  have hdeg : b * ψ g ^ k ∈ ℬ n := by
    have h0 : ψ g ^ k ∈ ℬ (k • 0) := SetLike.pow_mem_graded k (ψ.map_mem hg)
    rw [smul_zero] at h0
    simpa using SetLike.mul_mem_graded hb h0
  refine ⟨GradedRing.proj 𝒜 n a', k, ?_, ?_⟩
  · rw [GradedRing.proj_apply]
    exact SetLike.coe_mem _
  · rw [GradedRing.proj_apply, ψ.map_directSumDecompose, ← hgk,
      DirectSum.decompose_of_mem_same ℬ hdeg]

/-- If `ψ : 𝒜 → ℬ` is the localization at an element of degree zero, it induces a morphism on all of
`Proj ℬ`. -/
theorem mapDomain_eq_top_of_isLocalizationAway (ψ : 𝒜 →+*ᵍ ℬ) {g : A} (hg : g ∈ 𝒜 0)
    [Algebra A B] (halg : (algebraMap A B : A →+* B) = ψ.toRingHom) [IsLocalization.Away g B] :
    mapDomain 𝒜 ℬ ψ = ⊤ := by
  have hu : IsUnit (ψ g) := isUnit_of_isLocalizationAway 𝒜 ℬ ψ g halg
  refine top_le_iff.mp fun y _ ↦ (mem_mapDomain_iff 𝒜 ℬ ψ y).mpr ?_
  obtain ⟨m, b, hm, hb, hby⟩ := exists_homogeneous_pos_notMem ℬ y
  obtain ⟨a, k, ha, hak⟩ := exists_mem_graded_mul_pow 𝒜 ℬ ψ hg halg hb
  refine ⟨m, a, hm, ha, ?_⟩
  rw [hak]
  intro hmem
  exact hby (((Ideal.unit_mul_mem_iff_mem _ (hu.pow k)).mp (by rwa [mul_comm] at hmem)))

end Away

namespace GradedAlgebra

variable {S : Scheme.{u}} (𝒜 : GradedAlgebra S)

/-- The restriction map to a basic open `D(f) ⊆ U` induces a morphism on all of `Proj` of the
sections over `D(f)`. -/
theorem mapDomain_res_eq_top (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens)) :
    mapDomain (𝒜.grading U) (𝒜.grading (U.basicOpen f))
      (𝒜.res (S.basicOpen_le f)) = ⊤ := by
  let := 𝒜.algebra (U := U.basicOpen f) (V := U) (S.basicOpen_le f)
  have := 𝒜.isLocalization U f
  exact mapDomain_eq_top_of_isLocalizationAway _ _ _ (𝒜.str_mem U f)
    (𝒜.algebraMap_eq (U := U.basicOpen f) (V := U) (S.basicOpen_le f))

end GradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProj
