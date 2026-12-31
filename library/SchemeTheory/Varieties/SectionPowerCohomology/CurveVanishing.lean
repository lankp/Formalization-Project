/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionPowerCohomology/CurveVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.AmpleDegreeCriterion.CohomologyBridge
public import Preliminaries.SheavesOfModules.SectionPowerCohomology.CokernelSupport
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.CohomologyOfSchemes.SectionPowerCohomology.Localization
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing

/-!
# Vanishing of `H¹` after a twist by a power of a section with affine nonvanishing locus

Let `X` be a proper curve over a field `k`, let `ℒ` be an invertible `𝒪_X`-module with a global
section `s` whose nonvanishing locus `X_s` is nonempty and affine, and let `ℱ` be a coherent
`𝒪_X`-module. Then `H¹(X, ℱ ⊗ ℒ^{⊗ N}) = 0` for some `N ≥ 1`. This is a step of the proof of
[Stacks, Tag 0B5X]. Multiplication by `sⁿ` is surjective on `H¹`, because its cokernel has
zero-dimensional support, and some positive power of `s` annihilates `H¹(X, ℱ)`.

## Main results

* `AlgebraicGeometry.surjective_cohomologyOverFieldMap_one_of_isZero_cokernel`: a morphism of
  modules whose cokernel has vanishing `H¹` is surjective on `H¹` if `H²` vanishes on `X`.
* `AlgebraicGeometry.surjective_cohomologyOverFieldMap_one_twistHom`: multiplication by `sⁿ` is
  surjective on `H¹`.
* `AlgebraicGeometry.cohomologyOverFieldMap_twistHom_eq_zero_of_le`: a class of `H¹` annihilated by
  `sⁿ` is annihilated by `s^m` for `m ≥ n`.
* `AlgebraicGeometry.exists_isZero_cohomologyOverField_one_twist`: `H¹(X, ℱ ⊗ ℒ^{⊗ N}) = 0` for some
  `N ≥ 1`.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 01XR](https://stacks.math.columbia.edu/tag/01XR)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules (nonvanishingOpen)
open DCAG.Cohomology.TwistedGradedModule (twist)
open DCAG.Cohomology.TwistedLocalizationMap (twistHom mulPow actPow)

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### Surjectivity on `H¹` from the cokernel alone -/

/-- Let `X` be a proper scheme over a field on which the second cohomology of every module vanishes.
A morphism of `𝒪_X`-modules, not necessarily injective, whose cokernel has vanishing `H¹` induces a
surjection on `H¹`. -/
theorem surjective_cohomologyOverFieldMap_one_of_isZero_cokernel [IsProper f]
    {M N : X.Modules} (φ : M ⟶ N)
    (htwo : ∀ G : X.Modules, IsZero (cohomologyOverField k f G 2))
    (hcoker : IsZero (cohomologyOverField k f (cokernel φ) 1)) :
    Function.Surjective (cohomologyOverFieldMap k f φ 1) := by
  have hS : ∀ {A B : X.Modules} (g : A ⟶ B) [Epi g], (ShortComplex.kernelSequence g).ShortExact :=
    fun g ↦ .mk' (ShortComplex.kernelSequence_exact g) inferInstance (inferInstanceAs (Epi g))
  have hS₁ := hS (Abelian.factorThruImage φ)
  have hS₂ := hS (cokernel.π φ)
  obtain ⟨d₁, -, -, hgd₁, -⟩ := exists_cohomologyOverField_longExactSequence k f hS₁
  obtain ⟨d₂, -, hfg₂, -, -⟩ := exists_cohomologyOverField_longExactSequence k f hS₂
  have h₁ : Function.Surjective
      (cohomologyOverFieldMap k f (Abelian.factorThruImage φ) 1) := by
    have _ := ModuleCat.subsingleton_of_isZero
      (htwo (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₁)
    exact fun y ↦ (hgd₁ 1 y).1 (Subsingleton.elim _ _)
  have h₂ : Function.Surjective
      (cohomologyOverFieldMap k f (Abelian.image.ι φ) 1) := by
    have _ := ModuleCat.subsingleton_of_isZero
      (show IsZero (cohomologyOverField k f
        (ShortComplex.kernelSequence (cokernel.π φ)).X₃ 1) from hcoker)
    exact fun y ↦ (hfg₂ 1 y).1 (Subsingleton.elim _ _)
  have hcomp : cohomologyOverFieldMap k f (Abelian.factorThruImage φ) 1 ≫
      cohomologyOverFieldMap k f (Abelian.image.ι φ) 1 = cohomologyOverFieldMap k f φ 1 := by
    rw [← cohomologyOverFieldMap_comp]
    exact congrArg (fun ψ ↦ cohomologyOverFieldMap k f ψ 1) (Abelian.image.fac φ)
  intro z
  obtain ⟨y, hy⟩ := h₂ z
  obtain ⟨x, hx⟩ := h₁ y
  refine ⟨x, ?_⟩
  have hxz : (cohomologyOverFieldMap k f (Abelian.factorThruImage φ) 1 ≫
      cohomologyOverFieldMap k f (Abelian.image.ι φ) 1) x = z := by
    rw [ConcreteCategory.comp_apply, hx, hy]
  rwa [hcomp] at hxz

/-! ### Multiplication by a power of a section -/

section Section

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

variable (s : L.sections)

/-- Let `X` be an irreducible scheme of dimension at most one, proper over a field, and let `s` be a
global section of an invertible module `ℒ` with nonempty nonvanishing locus. For every coherent
module `ℱ`, multiplication by `sⁿ` induces a surjection `H¹(X, ℱ) → H¹(X, ℱ ⊗ ℒ^{⊗ n})`. -/
theorem surjective_cohomologyOverFieldMap_one_twistHom [IsProper f]
    [IrreducibleSpace (X : Type u)] (hdim : topologicalKrullDim X ≤ 1)
    (hne : (↑(nonvanishingOpen L s) : Set X).Nonempty)
    (F : X.Modules) (hF : _root_.SheafOfModules.IsCoherent F) (n : ℕ) :
    Function.Surjective (cohomologyOverFieldMap k f (twistHom X L s F n) 1) := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ := hF
  have hinvPow : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property
      (DCAG.SheafOfModules.TensorPower.tensorPower (DCAG.SheafOfModules.sectionSiteRing X)
        (DCAG.SheafOfModules.sectionSiteSheaf X) L (n : ℤ)) :=
    DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ L (n : ℤ)
  have _ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (DCAG.SheafOfModules.TensorPower.tensorPower (DCAG.SheafOfModules.sectionSiteRing X)
        (DCAG.SheafOfModules.sectionSiteSheaf X) L (n : ℤ)) := hinvPow
  have _ : _root_.SheafOfModules.IsCoherent (twist X L F (n : ℤ)) :=
    SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X F _
  have _ : (cokernel (twistHom X L s F n)).IsCoherent := isCoherent_cokernel _
  have hcompl : (↑(nonvanishingOpen L s) : Set X)ᶜ ≠ Set.univ :=
    Set.compl_ne_univ.mpr hne
  have hsupp : topologicalKrullDim
      (_root_.SheafOfModules.supp (cokernel (twistHom X L s F n))) ≤ 0 :=
    le_trans
      (_root_.topologicalKrullDim_le_of_subset
        (DCAG.Cohomology.TwistedLocalizationMap.supp_cokernel_twistHom_subset_compl
          X L s F n))
      (topologicalKrullDim_le_zero_of_isClosed_of_ne_univ hdim _
        (nonvanishingOpen L s).isOpen.isClosed_compl hcompl)
  exact surjective_cohomologyOverFieldMap_one_of_isZero_cokernel k f (twistHom X L s F n)
    (fun G ↦ isZero_cohomologyOverField_of_topologicalKrullDim_le k f G (d := 1)
      (by exact_mod_cast hdim) (by lia))
    (isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero k f
      (cokernel (twistHom X L s F n)) hsupp 1 Nat.one_pos)

/-- A class `ξ` in `H¹(X, ℱ)` is annihilated by multiplication by `sⁿ`, as a `k`-linear map, if and
only if the corresponding class of sheaf cohomology in abelian groups is annihilated by `sⁿ`. -/
theorem cohomologyOverFieldMap_twistHom_eq_zero_iff (F : X.Modules) (n : ℕ)
    (ξ : (cohomologyOverField k f F 1 : Type u)) :
    cohomologyOverFieldMap k f (twistHom X L s F n) 1 ξ = 0 ↔
      mulPow X L s F 1 ⊤ n (cohomologyOverFieldAddEquivHgroup k f F 1 ξ) = 0 := by
  have hnat := cohomologyOverFieldAddEquivHgroup_naturality k f (twistHom X L s F n) 1 ξ
  rw [show mulPow X L s F 1 ⊤ n (cohomologyOverFieldAddEquivHgroup k f F 1 ξ) =
      cohomologyOverFieldAddEquivHgroup k f (twist X L F (n : ℤ)) 1
        (cohomologyOverFieldMap k f (twistHom X L s F n) 1 ξ) from hnat.symm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact map_zero _
  · exact (cohomologyOverFieldAddEquivHgroup k f (twist X L F (n : ℤ)) 1).injective
      (h.trans (map_zero _).symm)

/-- If multiplication by `sⁿ` annihilates a class in `H¹(X, ℱ)`, then so does multiplication by
`s^m` for every `m ≥ n`. -/
theorem cohomologyOverFieldMap_twistHom_eq_zero_of_le (F : X.Modules) {n m : ℕ}
    (hnm : n ≤ m) (ξ : (cohomologyOverField k f F 1 : Type u))
    (h : cohomologyOverFieldMap k f (twistHom X L s F n) 1 ξ = 0) :
    cohomologyOverFieldMap k f (twistHom X L s F m) 1 ξ = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + n := ⟨m - n, by lia⟩
  rw [cohomologyOverFieldMap_twistHom_eq_zero_iff] at h ⊢
  rw [← DCAG.Cohomology.TwistedLocalizationMap.actPow_mulPow X L s F 1 ⊤ j n, h,
    DCAG.Cohomology.TwistedLocalizationMap.actPow_zero]

/-- A single power of `s` kills the finite-dimensional space `H¹(X, ℱ)` if each class is killed by
some power. -/
private theorem exists_forall_cohomologyOverFieldMap_twistHom_eq_zero (F : X.Modules)
    [FiniteDimensional k (cohomologyOverField k f F 1)]
    (h : ∀ ξ : (cohomologyOverField k f F 1 : Type u),
      ∃ n : ℕ, cohomologyOverFieldMap k f (twistHom X L s F n) 1 ξ = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ξ : (cohomologyOverField k f F 1 : Type u),
      cohomologyOverFieldMap k f (twistHom X L s F N) 1 ξ = 0 := by
  classical
  obtain ⟨S, hS⟩ :=
    (inferInstance : Module.Finite k (cohomologyOverField k f F 1 : Type u)).fg_top
  choose n hn using h
  have hle : (⊤ : Submodule k (cohomologyOverField k f F 1 : Type u)) ≤ LinearMap.ker
      (ModuleCat.Hom.hom (cohomologyOverFieldMap k f (twistHom X L s F (max (S.sup n) 1)) 1)) := by
    rw [← hS]
    exact Submodule.span_le.mpr fun v hv ↦ cohomologyOverFieldMap_twistHom_eq_zero_of_le k f L s F
      ((Finset.le_sup (Finset.mem_coe.mp hv)).trans (le_max_left _ _)) v (hn v)
  exact ⟨max (S.sup n) 1, le_max_right _ _, fun ξ ↦ hle Submodule.mem_top⟩

/-- Let `X` be an irreducible scheme of dimension at most one, proper over a field, and let `s` be a
global section of an invertible module `ℒ` whose nonvanishing locus is nonempty and affine. For
every coherent module `ℱ` there is an `N ≥ 1` with `H¹(X, ℱ ⊗ ℒ^{⊗ N}) = 0`. This is a step of the
proof of [Stacks, Tag 0B5X]. -/
theorem exists_isZero_cohomologyOverField_one_twist [IsProper f]
    [IrreducibleSpace (X : Type u)] (hdim : topologicalKrullDim X ≤ 1)
    (hU : IsAffineOpen (nonvanishingOpen L s))
    (hne : (↑(nonvanishingOpen L s) : Set X).Nonempty)
    (F : X.Modules) (hF : _root_.SheafOfModules.IsCoherent F) :
    ∃ N : ℕ, 1 ≤ N ∧ IsZero (cohomologyOverField k f (twist X L F (N : ℤ)) 1) := by
  classical
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have _ : _root_.SheafOfModules.IsQuasicoherent F :=
    @SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ F hF
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have _ : FiniteDimensional k (cohomologyOverField k f F 1) :=
    forall_finiteDimensional_cohomologyOverField_of_isProper k f F hF 1
  have hkill : ∀ ξ : (cohomologyOverField k f F 1 : Type u),
      ∃ n : ℕ, cohomologyOverFieldMap k f (twistHom X L s F n) 1 ξ = 0 := by
    intro ξ
    obtain ⟨n, hn⟩ :=
      DCAG.SheafOfModules.exists_mulPow_eq_zero_of_isAffineOpen_nonvanishingOpen X L s F hU 1
        Nat.one_pos (cohomologyOverFieldAddEquivHgroup k f F 1 ξ)
    exact ⟨n, (cohomologyOverFieldMap_twistHom_eq_zero_iff k f L s F n ξ).mpr hn⟩
  obtain ⟨N, hN, hzero⟩ :=
    exists_forall_cohomologyOverFieldMap_twistHom_eq_zero k f L s F hkill
  refine ⟨N, hN, ?_⟩
  have hsurj := surjective_cohomologyOverFieldMap_one_twistHom k f L s hdim hne F hF N
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj a
  obtain ⟨y, hy⟩ := hsurj b
  rw [← hx, ← hy, hzero, hzero]

end Section

end AlgebraicGeometry
