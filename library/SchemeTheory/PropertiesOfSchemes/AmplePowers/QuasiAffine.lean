/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePowers/QuasiAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.PropertiesOfSchemes.AmplePowers.Basic

/-!
# Quasi-affine schemes and ampleness of the structure sheaf

A scheme `X` is quasi-affine if and only if `𝒪_X` is ample ([Stacks, Tag 01QE]). This is proved here
for a family of modules in the place of the powers of `𝒪_X`, each with a global section that
vanishes nowhere and generates all global sections.

## Main definitions

* `DCAG.Ample.NonvanishingBasis M`: a global section of `M` that vanishes nowhere and whose
  multiples are all of `Γ(M, ⊤)`.

## Main results

* `DCAG.Ample.NonvanishingBasis.nonvanishingLocus_smul_gen`: `X_{r · b} = X.basicOpen r`.
* `DCAG.Ample.isQuasiAffine_iff_isAmpleForPowers`: the statement above.

## References

* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01P6](https://stacks.math.columbia.edu/tag/01P6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Ample

variable {X : Scheme.{u}} {M N : X.Modules}

/-- A global section of a module `M` that vanishes nowhere and whose multiples are all of `Γ(M, ⊤)`.
-/
structure NonvanishingBasis (M : X.Modules) where
  /-- The generating global section. -/
  gen : Γ(M, ⊤)
  /-- It vanishes nowhere. -/
  nonvanishing : nonvanishingLocus M gen = Set.univ
  /-- Its scalar multiples are all the global sections of `M`. -/
  surjective : Function.Surjective fun r : Γ(X, ⊤) ↦ r • gen

namespace NonvanishingBasis

/-- The nonvanishing locus of `r · b` is the basic open of `r`. -/
theorem nonvanishingLocus_smul_gen (b : NonvanishingBasis M) (r : Γ(X, ⊤)) :
    nonvanishingLocus M (r • b.gen) = ↑(X.basicOpen r) := by
  rw [nonvanishingLocus_smul, b.nonvanishing, Set.inter_univ]

/-- The nonvanishing locus of every global section of `M` is the basic open of a function. -/
theorem exists_basicOpen_eq (b : NonvanishingBasis M) (s : Γ(M, ⊤)) :
    ∃ r : Γ(X, ⊤), nonvanishingLocus M s = ↑(X.basicOpen r) := by
  obtain ⟨r, hr⟩ := b.surjective s
  exact ⟨r, hr ▸ b.nonvanishingLocus_smul_gen r⟩

/-- A `NonvanishingBasis`, transported along an isomorphism of modules. -/
noncomputable def ofIso (b : NonvanishingBasis M) (e : M ≅ N) : NonvanishingBasis N where
  gen := e.hom.app ⊤ b.gen
  nonvanishing := (nonvanishingLocus_congr e b.gen).trans b.nonvanishing
  surjective t := by
    obtain ⟨r, hr⟩ := b.surjective (e.inv.app ⊤ t)
    refine ⟨r, ?_⟩
    change r • e.hom.app ⊤ b.gen = t
    rw [← Scheme.Modules.Hom.app_smul, show r • b.gen = e.inv.app ⊤ t from hr]
    exact congr(($e.inv_hom_id).app ⊤ t)

end NonvanishingBasis

/-- A scheme `X` is quasi-affine if and only if the family `pow` is ample, if each `pow n` has a
global section that vanishes nowhere and generates all global sections ([Stacks, Tag 01QE], [EGA, II
5.1.2]). -/
theorem isQuasiAffine_iff_isAmpleForPowers (X : Scheme.{u}) (pow : ℤ → X.Modules)
    (b : ∀ n : ℤ, NonvanishingBasis (pow n)) :
    X.IsQuasiAffine ↔ IsAmpleForPowers X pow := by
  constructor
  · intro hqa
    refine ⟨hqa.toCompactSpace, fun x ↦ ?_⟩
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hxr, -⟩ :=
      (Scheme.IsQuasiAffine.isBasis_basicOpen X).exists_subset_of_mem_open
        (Set.mem_univ x) isOpen_univ
    exact ⟨1, le_refl 1, r • (b ((1 : ℕ) : ℤ)).gen, X.basicOpen r,
      ((b ((1 : ℕ) : ℤ)).nonvanishingLocus_smul_gen r).symm, hxr, hr⟩
  · rintro ⟨hc, h⟩
    refine Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen X fun x ↦ ?_
    obtain ⟨n, -, s, U, hU, hxU, hUaff⟩ := h x
    obtain ⟨r, hr⟩ := (b ((n : ℕ) : ℤ)).exists_basicOpen_eq s
    have hUr : U = X.basicOpen r := Opens.ext (hU.trans hr)
    exact ⟨r, hUr ▸ hUaff, hUr ▸ hxU⟩

end DCAG.Ample
