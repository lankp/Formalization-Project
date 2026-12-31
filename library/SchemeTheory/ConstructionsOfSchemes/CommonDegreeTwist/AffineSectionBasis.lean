/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CommonDegreeTwist/AffineSectionBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.NonvanishingLocus
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing

/-!
# The affine nonvanishing opens of the divisible twists are a basis on an open of `Proj`

Let `S` be a graded ring, `X = Proj(S)` and `Y ⊆ X` an open with a finite cover by standard opens
`D₊(f_i)`, the `f_i` homogeneous of one positive degree `d`. The affine nonvanishing opens of the
sections of `𝒪_Y(nd)`, for `n ≥ 1`, that come from elements of `S_{nd}` form a basis of the topology
of `Y`.

## Main definitions

* `DCAG.AlgebraicGeometry.CommonDegreeTwist.restrictedTwist`: The twist `𝒪(c)` of `Proj(S)`, pulled
  back to an open subscheme `Y`.
* `DCAG.AlgebraicGeometry.CommonDegreeTwist.restrictedDegreeSection`: The global section of `𝒪_Y(k)`
  given by a homogeneous element of degree `k`: the pullback to `Y` of the section of `𝒪(k)`.

## Main results

* `DCAG.AlgebraicGeometry.CommonDegreeTwist.nonvanishingLocus_restrictedDegreeSection`: Let `Y` be
  covered by standard opens of homogeneous elements of one degree `d`, and let `f` be homogeneous of
  degree `nd`. The nonvanishing locus on `Y` of the section of `𝒪(nd)` given by `f` is `D₊(f) ∩ Y`
  ([Stacks, Tag 01MW (5)]).
* `DCAG.AlgebraicGeometry.CommonDegreeTwist.isBasis_affineNonvanishing_restrictedTwist`: Let `Y` be
  an open of `Proj(S)` with a finite cover by standard opens of homogeneous elements of one positive
  degree `d`.

## References

* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.CommonDegreeTwist

universe u w t

/-! ### The two spellings of the nonvanishing locus -/

/-- The nonvanishing locus `DCAG.Ample.nonvanishingLocus` of a global section of a module on a
scheme is `DCAG.SheafOfModules.nonvanishingLocus` of the family of its restrictions. -/
theorem mem_nonvanishingLocus_sectionsOfTop_iff' {X : Scheme.{u}} (M : X.Modules)
    (m : Γ(M, ⊤)) (x : X) :
    x ∈ DCAG.Ample.nonvanishingLocus M m ↔
      x ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) M
        (DCAG.SheafOfModules.sectionsOfTop M m) :=
  Iff.trans (not_congr (DCAG.NonvanishingPullback.mem_maximalSmul_iff M x _))
    (DCAG.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_iff
      (X := X.toRingedSpace) M m x).symm

section Proj

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- At a point of the invertible locus `W_d` the global section of `𝒪(nd)` given by a homogeneous
element `f` of degree `nd` does not vanish if and only if the point lies in `D₊(f)` ([Stacks, Tag
01MV]). -/
theorem mem_nonvanishingLocus_degreeSection_iff' (d n : ℕ) (f : 𝒮 (n * d))
    {x : ProjectiveSpectrum.top 𝒮} (hx : x ∈ whereInvertible 𝒮 d) :
    x ∈ DCAG.Ample.nonvanishingLocus (X := AlgebraicGeometry.Proj 𝒮)
        (twistingSheaf 𝒮 ((n * d : ℕ) : ℤ)) (degreeSection 𝒮 (n * d) f) ↔
      x ∈ AlgebraicGeometry.Proj.basicOpen 𝒮 (f : S) :=
  (mem_nonvanishingLocus_sectionsOfTop_iff' (X := AlgebraicGeometry.Proj 𝒮)
      (twistingSheaf 𝒮 ((n * d : ℕ) : ℤ)) (degreeSection 𝒮 (n * d) f) x).trans
    (mem_nonvanishingLocus_degreeSection_iff 𝒮 d n f hx)

/-! ### The twists and their sections on an open subscheme -/

/-- The twist `𝒪(c)` of `Proj(S)`, pulled back to an open subscheme `Y`. -/
noncomputable abbrev restrictedTwist (Y : (AlgebraicGeometry.Proj 𝒮).Opens) (c : ℤ) :
    Y.toScheme.Modules :=
  (modulePullback Y.ι.toLRSHom.toShHom).obj (twistingSheaf 𝒮 c)

/-- The global section of `𝒪_Y(k)` given by a homogeneous element of degree `k`: the pullback to `Y`
of the section of `𝒪(k)`. -/
noncomputable def restrictedDegreeSection (Y : (AlgebraicGeometry.Proj 𝒮).Opens) (k : ℕ)
    (f : 𝒮 k) : Γ(restrictedTwist 𝒮 Y (k : ℤ), ⊤) :=
  DCAG.NonvanishingPullback.pullbackGlobalSection Y.ι (twistingSheaf 𝒮 (k : ℤ))
    (degreeSection 𝒮 k f)

/-- Let `Y` be covered by standard opens of homogeneous elements of one degree `d`, and let `f` be
homogeneous of degree `nd`. The nonvanishing locus on `Y` of the section of `𝒪(nd)` given by `f` is
`D₊(f) ∩ Y` ([Stacks, Tag 01MW (5)]). -/
theorem nonvanishingLocus_restrictedDegreeSection
    (Y : (AlgebraicGeometry.Proj 𝒮).Opens)
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 Y) (n : ℕ) (f : 𝒮 (n * C.degree)) :
    DCAG.Ample.nonvanishingLocus (restrictedTwist 𝒮 Y ((n * C.degree : ℕ) : ℤ))
        (restrictedDegreeSection 𝒮 Y (n * C.degree) f) =
      ((Y.ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮 (f : S) : Y.toScheme.Opens) :
        Set Y.toScheme) := by
  refine Eq.trans (DCAG.NonvanishingPullback.preimage_nonvanishingLocus Y.ι
    (twistingSheaf 𝒮 ((n * C.degree : ℕ) : ℤ)) (degreeSection 𝒮 (n * C.degree) f)).symm ?_
  refine Set.ext fun z ↦ ?_
  exact mem_nonvanishingLocus_degreeSection_iff' 𝒮 C.degree n f
    (le_whereInvertible 𝒮 Y C z.2)

/-! ### The basis of affine nonvanishing loci -/

/-- A `d`-th power of a product of homogeneous elements of degrees `i` and `d` is homogeneous of
degree `(d + i)d`, a multiple of `d`. -/
private theorem pow_mem_graded_mul (d i : ℕ) {a : S} (ha : a ∈ 𝒮 (i + d)) :
    a ^ d ∈ 𝒮 ((d + i) * d) := by
  have h := SetLike.pow_mem_graded (A := 𝒮) d ha
  rwa [show d • (i + d) = (d + i) * d from by rw [smul_eq_mul]; ring] at h

/-- Let `Y` be covered by standard opens of homogeneous elements of one degree `d`. Every
neighbourhood in `Proj(S)` of a point of `Y` contains a standard open neighbourhood `D₊(h)` with `h`
homogeneous of degree `nd` and `n ≥ 1`. -/
private theorem exists_basicOpen_le_of_commonDegreeCover {Y : (AlgebraicGeometry.Proj 𝒮).Opens}
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 Y) {W : (AlgebraicGeometry.Proj 𝒮).Opens}
    {x : AlgebraicGeometry.Proj 𝒮} (hxY : x ∈ Y) (hxW : x ∈ W) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ h ∈ 𝒮 (n * C.degree), x ∈ AlgebraicGeometry.Proj.basicOpen 𝒮 h ∧
      AlgebraicGeometry.Proj.basicOpen 𝒮 h ≤ W := by
  obtain ⟨i, p, -, hp, hxp, hpW⟩ := ProjectiveSpectrum.exists_homogeneous_basicOpen_le 𝒮 hxW
  rw [← C.iSup_basicOpen_inf_eq] at hxY
  obtain ⟨g, hg, hxg⟩ := by simpa only [Opens.mem_iSup, exists_prop] using hxY
  have hD : AlgebraicGeometry.Proj.basicOpen 𝒮 ((p * g) ^ C.degree) =
      AlgebraicGeometry.Proj.basicOpen 𝒮 p ⊓ AlgebraicGeometry.Proj.basicOpen 𝒮 g := by
    rw [AlgebraicGeometry.Proj.basicOpen_pow _ _ _ C.degree_pos,
      AlgebraicGeometry.Proj.basicOpen_mul]
  refine ⟨C.degree + i, C.degree_pos.trans_le (Nat.le_add_right _ _), (p * g) ^ C.degree,
    pow_mem_graded_mul 𝒮 C.degree i (SetLike.mul_mem_graded hp (C.sections_mem g hg)), ?_⟩
  rw [hD]
  exact ⟨⟨hxp, hxg.1⟩, inf_le_left.trans hpW⟩

/-- Let `Y` be an open of `Proj(S)` with a finite cover by standard opens of homogeneous elements of
one positive degree `d`. The affine opens among the nonvanishing loci `Y_s`, for `s` a global
section of `𝒪_Y(nd)` with `n ≥ 1`, form a basis of the topology of `Y` ([Stacks, Tag 01MW (7)]). -/
theorem isBasis_affineNonvanishing_restrictedTwist
    (Y : (AlgebraicGeometry.Proj 𝒮).Opens)
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 Y) :
    Opens.IsBasis {V : Y.toScheme.Opens | ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : Γ(restrictedTwist 𝒮 Y ((n * C.degree : ℕ) : ℤ), ⊤),
        IsAffineOpen V ∧ (V : Set Y.toScheme) =
          DCAG.Ample.nonvanishingLocus
            (restrictedTwist 𝒮 Y ((n * C.degree : ℕ) : ℤ)) s} := by
  rw [Opens.isBasis_iff_nbhd]
  intro V x hxV
  obtain ⟨n, hn, h, hh, hxh, hhV⟩ := exists_basicOpen_le_of_commonDegreeCover 𝒮 C x.2
    (show Y.ι x ∈ Y.ι ''ᵁ V from ⟨x, hxV, rfl⟩)
  have hY : AlgebraicGeometry.Proj.basicOpen 𝒮 h ≤ Y.ι.opensRange :=
    hhV.trans (Y.ι.image_le_opensRange V)
  exact ⟨Y.ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮 h,
    ⟨n, hn, restrictedDegreeSection 𝒮 Y (n * C.degree) ⟨h, hh⟩,
      (AlgebraicGeometry.Proj.isAffineOpen_basicOpen 𝒮 h hh
        (Nat.mul_pos hn C.degree_pos)).preimage_of_isOpenImmersion Y.ι hY,
      (nonvanishingLocus_restrictedDegreeSection 𝒮 Y C n ⟨h, hh⟩).symm⟩,
    hxh, (Y.ι.preimage_mono hhV).trans (Y.ι.preimage_image_eq V).le⟩

end Proj

end DCAG.AlgebraicGeometry.CommonDegreeTwist
