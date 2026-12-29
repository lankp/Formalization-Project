/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CommonDegreeTwist/AffineSectionBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.NonvanishingPullback.StalkBridge
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.NonvanishingLocus
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic

/-!
# The affine nonvanishing opens of the divisible twists are a basis on an open of `Proj`

Let `S` be a graded ring, `X = Proj(S)` and `Y ⊆ X` an open admitting a finite cover by standard
opens `D₊(f_i)` with the `f_i` homogeneous of one common positive degree `d`. For `n ≥ 1` and
`f ∈ S_{nd}` the global section of `𝒪(nd)` attached to `f` restricts to a global section `s` of
`𝒪_Y(nd)`, and its nonvanishing locus is `D₊(f) ∩ Y`. Since the standard opens `D₊(f)` are a
basis for the topology of `X` and are affine, the affine opens so obtained are a basis for the
topology of `Y`.

## Main definitions

* `DCAG.AlgebraicGeometry.CommonDegreeTwist.restrictedTwist`: the twist `𝒪(c)` of `Proj(S)`
  pulled back to an open subscheme.
* `DCAG.AlgebraicGeometry.CommonDegreeTwist.restrictedDegreeSection`: the global section of
  `𝒪_Y(k)` attached to a homogeneous element of degree `k`.

## Main results

* `DCAG.AlgebraicGeometry.CommonDegreeTwist.nonvanishingLocus_restrictedDegreeSection`: the
  nonvanishing locus of that section is `D₊(f) ∩ Y`, in the spelling the ample theory uses. This
  is the form of **Stacks Tag 01MW (5)** on the open subscheme `Y` rather than on `Proj(S)`.
* `DCAG.AlgebraicGeometry.CommonDegreeTwist.isBasis_affineNonvanishing_restrictedTwist`:
  **Stacks Tag 01MW (7)**, the affine nonvanishing opens are a basis for the topology of `Y`.

## The route

Three inputs, all in the library.

* **Stacks Tag 01MV** on `Proj(S)`,
  `DCAG.AlgebraicGeometry.ProjInvertibleLocus.mem_nonvanishingLocus_degreeSection_iff`, which
  is stated at the ringed-space spelling of the nonvanishing locus,
  `DCAG.SheafOfModules.nonvanishingLocus`.
* **Stacks Tag 0H78** for a morphism of schemes,
  `DCAG.NonvanishingPullback.preimage_nonvanishingLocus`, at the scheme spelling
  `DCAG.Ample.nonvanishingLocus`, which is the one ampleness is written over.
* The standard opens: they form a basis (`AlgebraicGeometry.Proj.isBasis_basicOpen`), they are
  affine in positive degree (`AlgebraicGeometry.Proj.isAffineOpen_basicOpen`), and
  `AlgebraicGeometry.Proj.basicOpen_pow` lets the degree of the defining element be raised to a
  multiple of `d` without changing the open.

The two spellings of the nonvanishing locus are reconciled once, in
`mem_nonvanishingLocus_sectionsOfTop_iff'`, for an arbitrary scheme: the only genuine difference
is the module structure on the stalk, and
`DCAG.NonvanishingPullback.mem_maximalSmul_iff` identifies the two.

## Implementation notes

Given a point `x` of `Y` and an open `V ∋ x` of `Y`, the source picks a standard open
`D₊(r) ⊆ Y.ι(V)` and a member `D₊(g)` of the cover containing `x`. Writing `p` for the degree-`i`
homogeneous component of `r` that does not vanish at `x`, the element `(pg)^d` is homogeneous of
degree `(d + i)d`, a multiple of `d`, and `D₊((pg)^d) = D₊(p) ∩ D₊(g) ⊆ D₊(r)`, so its preimage in
`Y` is an affine open between `x` and `V`.

The ambient scheme has to be supplied explicitly to `DCAG.Ample.nonvanishingLocus` at
`Proj(S)`: its type is `X.Modules` for an implicit scheme `X`, and recovering `X` from the type
of `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf` is a higher-order unification
problem that elaboration does not solve.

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

/-- **The two spellings of the nonvanishing locus of Stacks Tag 01CY agree.**
`DCAG.Ample.nonvanishingLocus`, which the ample theory is written over, takes a global section
of a module on a scheme; `DCAG.SheafOfModules.nonvanishingLocus` takes a
restriction-compatible family of sections of a module on a ringed space. The germ of the section
is the same element in both, and the submodule `𝔪_x · M_x` is the same submodule by
`DCAG.NonvanishingPullback.mem_maximalSmul_iff`. -/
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

/-- **Stacks Tag 01MV in the spelling the ample theory uses.** At a point of the invertible locus
`W_d` the global section of `𝒪(nd)` attached to a homogeneous element `f` of degree `nd` is
nonvanishing exactly on the standard open `D₊(f)`. -/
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

/-- The global section of `𝒪_Y(k)` attached to a homogeneous element of degree `k`: the global
section of `𝒪(k)` of Stacks Tag 01MP, pulled back along the open immersion. -/
noncomputable def restrictedDegreeSection (Y : (AlgebraicGeometry.Proj 𝒮).Opens) (k : ℕ)
    (f : 𝒮 k) : Γ(restrictedTwist 𝒮 Y (k : ℤ), ⊤) :=
  DCAG.NonvanishingPullback.pullbackGlobalSection Y.ι (twistingSheaf 𝒮 (k : ℤ))
    (degreeSection 𝒮 k f)

/-- **Stacks Tag 01MW (5) on the open subscheme.** For `Y` covered by standard opens of one
common degree `d` and `f` homogeneous of degree `nd`, the nonvanishing locus on `Y` of the
restricted global section of `𝒪(nd)` attached to `f` is `D₊(f) ∩ Y`. -/
theorem nonvanishingLocus_restrictedDegreeSection
    (Y : (AlgebraicGeometry.Proj 𝒮).Opens)
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 Y) (n : ℕ) (f : 𝒮 (n * C.degree)) :
    DCAG.Ample.nonvanishingLocus (restrictedTwist 𝒮 Y ((n * C.degree : ℕ) : ℤ))
        (restrictedDegreeSection 𝒮 Y (n * C.degree) f) =
      ((Y.ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮 (f : S) : Y.toScheme.Opens) :
        Set Y.toScheme) := by
  refine Eq.trans (DCAG.NonvanishingPullback.preimage_nonvanishingLocus Y.ι
    (twistingSheaf 𝒮 ((n * C.degree : ℕ) : ℤ)) (degreeSection 𝒮 (n * C.degree) f)).symm ?_
  refine Set.ext fun z => ?_
  exact mem_nonvanishingLocus_degreeSection_iff' 𝒮 C.degree n f
    (le_whereInvertible 𝒮 Y C z.2)

/-! ### Stacks Tag 01MW (6) and (7) -/

/-- A `d`-th power of a product of homogeneous elements of degrees `i` and `d` is homogeneous of
degree `(d + i)d`, a multiple of `d`. -/
private theorem pow_mem_graded_mul (d i : ℕ) {a : S} (ha : a ∈ 𝒮 (i + d)) :
    a ^ d ∈ 𝒮 ((d + i) * d) := by
  have h := SetLike.pow_mem_graded (A := 𝒮) d ha
  rwa [show d • (i + d) = (d + i) * d from by rw [smul_eq_mul]; ring] at h

/-- **Stacks Tag 01MW (7).** Let `Y` be an open of `Proj(S)` admitting a finite cover by standard
opens defined by homogeneous elements of one common positive degree `d`. Then the affine opens
among the nonvanishing loci `Y_s`, for `s` a global section of `𝒪_Y(nd)` with `n ≥ 1`, form a
basis for the topology of `Y`. -/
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
  have hd : 0 < C.degree := C.degree_pos
  obtain ⟨D₀, hD₀, hxr, hrV⟩ :=
    Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.Proj.isBasis_basicOpen 𝒮)
      (show Y.ι.base x ∈ Y.ι ''ᵁ V from ⟨x, hxV, rfl⟩)
  obtain ⟨r, rfl⟩ := hD₀
  rw [AlgebraicGeometry.Proj.basicOpen_eq_iSup_proj] at hxr
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxr
  have hxcov : Y.ι.base x ∈
      ⨆ g ∈ C.sections, AlgebraicGeometry.Proj.basicOpen 𝒮 g ⊓ Y := by
    rw [C.iSup_basicOpen_inf_eq]
    exact x.2
  obtain ⟨g, hgcov⟩ := Opens.mem_iSup.mp hxcov
  obtain ⟨hg, hxg⟩ := Opens.mem_iSup.mp hgcov
  have hpdeg : GradedRing.proj 𝒮 i r ∈ 𝒮 i := by
    rw [GradedRing.proj_apply]
    exact SetLike.coe_mem _
  have hq : GradedRing.proj 𝒮 i r * g ∈ 𝒮 (i + C.degree) :=
    SetLike.mul_mem_graded hpdeg (C.sections_mem g hg)
  have hh : (GradedRing.proj 𝒮 i r * g) ^ C.degree ∈ 𝒮 ((C.degree + i) * C.degree) :=
    pow_mem_graded_mul 𝒮 C.degree i hq
  have hDeq : AlgebraicGeometry.Proj.basicOpen 𝒮 ((GradedRing.proj 𝒮 i r * g) ^ C.degree) =
      AlgebraicGeometry.Proj.basicOpen 𝒮 (GradedRing.proj 𝒮 i r) ⊓
        AlgebraicGeometry.Proj.basicOpen 𝒮 g := by
    rw [AlgebraicGeometry.Proj.basicOpen_pow _ _ _ hd, AlgebraicGeometry.Proj.basicOpen_mul]
  have hxD : Y.ι.base x ∈
      AlgebraicGeometry.Proj.basicOpen 𝒮 ((GradedRing.proj 𝒮 i r * g) ^ C.degree) := by
    rw [hDeq]
    exact ⟨hxi, hxg.1⟩
  have hDr : AlgebraicGeometry.Proj.basicOpen 𝒮 ((GradedRing.proj 𝒮 i r * g) ^ C.degree) ≤
      AlgebraicGeometry.Proj.basicOpen 𝒮 r := by
    rw [hDeq]
    refine inf_le_left.trans ?_
    calc AlgebraicGeometry.Proj.basicOpen 𝒮 (GradedRing.proj 𝒮 i r)
        ≤ ⨆ j : ℕ, AlgebraicGeometry.Proj.basicOpen 𝒮 (GradedRing.proj 𝒮 j r) :=
          le_iSup (fun j : ℕ => AlgebraicGeometry.Proj.basicOpen 𝒮 (GradedRing.proj 𝒮 j r)) i
      _ = AlgebraicGeometry.Proj.basicOpen 𝒮 r :=
          (AlgebraicGeometry.Proj.basicOpen_eq_iSup_proj 𝒮 r).symm
  have hDV : AlgebraicGeometry.Proj.basicOpen 𝒮 ((GradedRing.proj 𝒮 i r * g) ^ C.degree) ≤
      Y.ι ''ᵁ V := hDr.trans hrV
  have hDY : AlgebraicGeometry.Proj.basicOpen 𝒮 ((GradedRing.proj 𝒮 i r * g) ^ C.degree) ≤ Y :=
    hDV.trans ((Y.ι.image_le_opensRange V).trans (Scheme.Opens.opensRange_ι Y).le)
  have hWaff : IsAffineOpen
      (Y.ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮 ((GradedRing.proj 𝒮 i r * g) ^ C.degree)) := by
    refine (AlgebraicGeometry.Proj.isAffineOpen_basicOpen 𝒮 _ hh
      (Nat.mul_pos (by omega) hd)).preimage_of_isOpenImmersion Y.ι ?_
    rw [Scheme.Opens.opensRange_ι]
    exact hDY
  have hWV : Y.ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮
      ((GradedRing.proj 𝒮 i r * g) ^ C.degree) ≤ V :=
    (Y.ι.preimage_mono hDV).trans (Y.ι.preimage_image_eq V).le
  refine ⟨Y.ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮
      ((GradedRing.proj 𝒮 i r * g) ^ C.degree),
    ⟨C.degree + i, by omega,
      restrictedDegreeSection 𝒮 Y ((C.degree + i) * C.degree) ⟨_, hh⟩, hWaff, ?_⟩,
    hxD, hWV⟩
  exact (nonvanishingLocus_restrictedDegreeSection 𝒮 Y C (C.degree + i) ⟨_, hh⟩).symm

end Proj

end DCAG.AlgebraicGeometry.CommonDegreeTwist

end
