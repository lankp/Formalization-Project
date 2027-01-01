/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DepthFromExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.MatlisExtComparison
public import Mathlib.RingTheory.Regular.LinearMap
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds

/-!
# Depth and Ext into a normalized dualizing complex

The depth of a nonzero finite module `M` over a Noetherian local ring with normalized dualizing
complex `ω` is the least `δ ≥ 0` with `Ext^{-δ}(M, ω) ≠ 0`.

## Main results

* `Dualizing.depth_eq_least_nonzero_negative_ext`: the depth of `M` is the least `δ` with
  `Ext^{-δ}(M, ω) ≠ 0` ([Stacks, Tag 0A7U (3)]).

## References

* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing

/-- `Ext^i(M, ω)` vanishes for `i > 0`. -/
private lemma positive_ext_subsingleton_normalized
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (hω : IsNormalizedDualizingComplex ω) (i : ℤ) (hi : 0 < i) :
    Subsingleton (moduleExtInto M ω i) := by
  by_cases hM : Nontrivial M
  · obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast A M
    exact not_nontrivial_iff_subsingleton.mp fun hExt ↦
      (not_lt.mpr (ext_degree_mem_Icc_of_nontrivial ω hω d hd i hExt).2) hi
  · have : IsZero ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
      (ModuleCat.of A M)) := Functor.map_isZero _
      (ModuleCat.isZero_iff_subsingleton.mpr (not_nontrivial_iff_subsingleton.mp hM))
    exact ⟨fun x y ↦ this.eq_of_src x y⟩

/-- The image of a linear map out of the residue field is killed by the maximal ideal. -/
private lemma apply_mem_maximalIdealPowerTorsion {A : Type u} [CommRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] (f : IsLocalRing.ResidueField A →ₗ[A] M)
    (x : IsLocalRing.ResidueField A) : f x ∈ maximalIdealPowerTorsion (A := A) M := by
  change f x ∈ (IsLocalRing.maximalIdeal A).primaryComponent M
  rw [Ideal.primaryComponent_mem]
  refine ⟨1, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  intro a
  have ha' : (a : A) ∈ IsLocalRing.maximalIdeal A := by simpa using a.property
  have hs : (a : A) • x = 0 := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk ((a : A) * r) : A ⧸ IsLocalRing.maximalIdeal A) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact (IsLocalRing.maximalIdeal A).mul_mem_right r ha'
  rw [← map_smul f (a : A) x, hs, map_zero]

/-- A monomorphism out of the residue field is nonzero. -/
private lemma ne_zero_of_mono_uliftResidueField {A : Type u} [CommRing A] [IsLocalRing A]
    {E : ModuleCat.{max v u} A}
    (i : (ModuleCat.uliftFunctor.{v} A).obj (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E)
    [Mono i] : i ≠ 0 := by
  intro hz
  have hinj : Function.Injective i.hom := ModuleCat.mono_iff_injective i |>.mp inferInstance
  have hmap : i.hom = 0 := by simpa using congrArg (fun j ↦ j.hom) hz
  exact not_subsingleton (ULift.{v} (A ⧸ IsLocalRing.maximalIdeal A))
    ⟨fun x y ↦ hinj (by rw [hmap]; rfl)⟩

/-- If the residue field embeds in `M`, the torsion submodule of `M` has a nonzero map to an
injective hull of the residue field. -/
private lemma nontrivial_hom_to_injectiveHull
    {A : Type u} [CommRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M]
    {E : Type (max v u)} [AddCommGroup E] [Module A E]
    (f : IsLocalRing.ResidueField A →ₗ[A] M)
    (hf : Function.Injective f)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶
        ModuleCat.of A E)
    [Mono i]
    [CategoryTheory.Injective (ModuleCat.of A E)] :
    Nontrivial
      ((maximalIdealPowerTorsion (A := A) M) →ₗ[A]
        E) := by
  let T := maximalIdealPowerTorsion (A := A) M
  let fT : IsLocalRing.ResidueField A →ₗ[A] T := f.codRestrict T fun x ↦
    apply_mem_maximalIdealPowerTorsion f x
  have hfT : Function.Injective fT := fun x y hxy ↦
    hf (by simpa [fT] using congrArg (fun z : T ↦ (z : M)) hxy)
  let fi : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ ModuleCat.of A T :=
    ModuleCat.ofHom (fT.comp ULift.moduleEquiv.toLinearMap)
  have : Mono fi :=
    (ModuleCat.mono_iff_injective fi).mpr (hfT.comp ULift.moduleEquiv.injective)
  let g : ModuleCat.of A T ⟶ ModuleCat.of A E := CategoryTheory.Injective.factorThru i fi
  have hcomp : fi ≫ g = i := CategoryTheory.Injective.comp_factorThru i fi
  have hg : g ≠ 0 := fun hz ↦ ne_zero_of_mono_uliftResidueField i (by rw [← hcomp, hz, comp_zero])
  exact nontrivial_of_ne g.hom 0 fun h ↦ hg (ModuleCat.hom_ext h)

/-- The residue field embeds in a nonzero finite module of depth zero. -/
private lemma exists_residueField_mono_of_depth_zero
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M]
    (hdepth : Module.depth A (IsLocalRing.maximalIdeal A) M = 0) :
    ∃ f : (A ⧸ IsLocalRing.maximalIdeal A) →ₗ[A] M, Function.Injective f := by
  have hdepthSup : Module.depthSup A (IsLocalRing.maximalIdeal A) M = 0 := by
    rwa [Module.depth, ite_eq_right (Module.maximalIdeal_smul_top_ne_top _),
      ← Module.depthSup_eq_iSup] at hdepth
  have hHom : Nontrivial ((A ⧸ IsLocalRing.maximalIdeal A) →ₗ[A] M) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    obtain ⟨r, hrann, hreg⟩ :=
      (IsSMulRegular.subsingleton_linearMap_iff (R := A)
        (M := M) (N := A ⧸ IsLocalRing.maximalIdeal A)).mp hsub
    rw [Ideal.annihilator_quotient] at hrann
    have hregSeq : RingTheory.Sequence.IsRegular M [r] := by
      have : Nontrivial (QuotSMulTop r M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hrann
      rw [RingTheory.Sequence.isRegular_cons_iff]
      exact ⟨hreg, RingTheory.Sequence.IsRegular.nil A (QuotSMulTop r M)⟩
    have hle : (1 : ℕ∞) ≤ Module.depthSup A (IsLocalRing.maximalIdeal A) M := by
      simpa using Module.le_depthSup (R := A) (I := IsLocalRing.maximalIdeal A)
        (M := M) (rs := [r]) (hreg := hregSeq) (hmem := by simpa using hrann)
    simp [hdepthSup] at hle
  obtain ⟨f, hf⟩ := exists_ne (0 : (A ⧸ IsLocalRing.maximalIdeal A) →ₗ[A] M)
  have : IsSimpleModule A (A ⧸ IsLocalRing.maximalIdeal A) := by
    rw [isSimpleModule_iff_quot_maximal]
    exact ⟨IsLocalRing.maximalIdeal A, IsLocalRing.maximalIdeal.isMaximal A,
      ⟨LinearEquiv.refl A _⟩⟩
  exact ⟨f, (LinearMap.injective_or_eq_zero f).resolve_right hf⟩

/-- If `M` has depth zero, then `Ext^0(M, ω)` is nonzero. -/
private lemma ext_zero_nontrivial_of_depth_zero
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (hω : IsNormalizedDualizingComplex ω)
    (hM : Nontrivial M)
    (hdepth : Module.depth A (IsLocalRing.maximalIdeal A) M = 0) :
    Nontrivial (moduleExtInto M ω 0) := by
  obtain ⟨f, hf⟩ := exists_residueField_mono_of_depth_zero hdepth
  let kObj := (ModuleCat.uliftFunctor.{v} A).obj
    (ModuleCat.of A (IsLocalRing.ResidueField A))
  obtain ⟨E, i, _, hiHull⟩ := Module.exists_isInjectiveHull A kObj
  obtain ⟨c⟩ := exists_naturalMatlisExtComparison
    (A := A) (ω := ω) (hω := hω) (E := E) (j := i) hiHull
  let T := maximalIdealPowerTorsion (A := A) M
  have : CategoryTheory.Injective (ModuleCat.of A E) := hiHull.1
  have : Nontrivial (T →ₗ[A] E) := nontrivial_hom_to_injectiveHull f hf i
  let e := c.equiv T (isFiniteLength_maximalIdealPowerTorsion A M)
  have : Subsingleton
      (moduleExtInto (quotientMaximalIdealPowerTorsion (A := A) M) ω 1) :=
    positive_ext_subsingleton_normalized ω hω 1 (by norm_num)
  have hsurj : Function.Surjective (e.toAddMonoidHom.comp (extRestriction M ω 0)) :=
    fun y ↦ (exact_matlisRestriction_boundary A M E ω c y).mp (Subsingleton.elim _ _)
  exact hsurj.nontrivial

/-- The depth of a nonzero finite module over a Noetherian local ring is finite. -/
private lemma exists_depth_eq_natCast
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] :
    ∃ d : ℕ, Module.depth A (IsLocalRing.maximalIdeal A) M = (d : ℕ∞) := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (Module.depth_lt_top A
    (IsLocalRing.maximalIdeal A) M (Module.maximalIdeal_smul_top_ne_top (R := A) M)).ne
  exact ⟨d, hd.symm⟩

/-- The inductive step: the statement for `M` and `d + 1`, from that for the quotient of `M` by a
regular element and `d`. -/
private lemma ext_depth_step {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (ω : DerivedCategory (ModuleCat.{max v u} A)) (hω : IsNormalizedDualizingComplex ω)
    {r : A} (hr : r ∈ IsLocalRing.maximalIdeal A) (hreg : IsSMulRegular M r) {d : ℕ}
    (hnontriv : Nontrivial (moduleExtInto (QuotSMulTop r M) ω (-(d : ℤ))))
    (hvanish : ∀ i : ℤ, -(d : ℤ) < i → ¬ Nontrivial (moduleExtInto (QuotSMulTop r M) ω i)) :
    Nontrivial (moduleExtInto M ω (-((d + 1 : ℕ) : ℤ))) ∧
      ∀ i : ℤ, -((d + 1 : ℕ) : ℤ) < i → ¬ Nontrivial (moduleExtInto M ω i) := by
  have hvanish' (i : ℤ) (hi : -((d + 1 : ℕ) : ℤ) < i) : Subsingleton (moduleExtInto M ω i) :=
    ext_subsingleton_of_regular_quotient_subsingleton ω hω hr hreg i
      (not_nontrivial_iff_subsingleton.mp (hvanish (i + 1) (by lia)))
  have hdegree : -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by lia
  have : Nontrivial (moduleExtInto (QuotSMulTop r M) ω (-((d + 1 : ℕ) : ℤ) + 1)) := by
    simpa [hdegree] using hnontriv
  have := hvanish' (-((d + 1 : ℕ) : ℤ) + 1) (by lia)
  have hsurj : Function.Surjective (extConnecting M ω r hreg (-((d + 1 : ℕ) : ℤ))) := fun y ↦
    (exact_extConnecting_extFromQuotient M ω r hreg _ y).mp (Subsingleton.elim _ _)
  exact ⟨hsurj.nontrivial, fun i hi ↦ not_nontrivial_iff_subsingleton.mpr (hvanish' i hi)⟩

/-- If a nonzero finite module `M` has depth `d`, then `Ext^{-d}(M, ω)` is nonzero and `Ext^i(M,
ω)` vanishes for `i > -d`. -/
private theorem ext_depth_induction
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (hω : IsNormalizedDualizingComplex ω) :
    ∀ d : ℕ, ∀ (M : Type (max v u)) [AddCommGroup M] [Module A M]
      [Module.Finite A M] [Nontrivial M],
      Module.depth A (IsLocalRing.maximalIdeal A) M = (d : ℕ∞) →
      (Nontrivial (moduleExtInto M ω (-(d : ℤ))) ∧
        ∀ i : ℤ, -(d : ℤ) < i → ¬ Nontrivial (moduleExtInto M ω i)) := by
  intro d
  induction d with
  | zero =>
    intro M _ _ _ _ hdepth
    exact ⟨ext_zero_nontrivial_of_depth_zero ω hω inferInstance hdepth, fun i hi ↦
      not_nontrivial_iff_subsingleton.mpr
        (positive_ext_subsingleton_normalized (M := M) ω hω i (by simpa using hi))⟩
  | succ d ih =>
    intro M _ _ _ _ hdepth
    obtain ⟨r, hr, hreg⟩ := (Module.one_le_depth_iff_exists_isSMulRegular _).mp
      (by rw [hdepth]; exact_mod_cast Nat.succ_pos d :
        1 ≤ Module.depth A (IsLocalRing.maximalIdeal A) M)
    have : Nontrivial (QuotSMulTop r M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hr
    have hrec := (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
      (IsLocalRing.maximalIdeal A) M).1 r hr hreg
    have hqdepth : Module.depth A (IsLocalRing.maximalIdeal A) (QuotSMulTop r M) =
        (d : ℕ∞) := by
      rw [hdepth, Nat.cast_succ] at hrec
      exact WithTop.add_right_cancel (by exact_mod_cast (ENat.natCast_ne_top 1)) hrec
    obtain ⟨hqnontriv, hqvanish⟩ := ih (QuotSMulTop r M) hqdepth
    exact ext_depth_step ω hω hr hreg hqnontriv hqvanish

/-- **Stacks Project, Tag 0A7U, part (3).** The depth of a nonzero finite module `M` over a
Noetherian local ring is the least integer `δ ≥ 0` for which `Ext^{-δ}(M, ω)` is nonzero. -/
@[stacks 0A7U "depth_from_ext"]
theorem depth_eq_least_nonzero_negative_ext
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)}
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (hω : IsNormalizedDualizingComplex ω)
    (hM : Nontrivial M) :
    ∃ delta : ℕ,
      IsLeast
          {i : ℕ |
            Nontrivial
              (DerivedCategory.Ext
                ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
                  (ModuleCat.of A M))
                ω (-(i : ℤ)))}
          delta ∧
        Module.depth A (IsLocalRing.maximalIdeal A) M = (delta : ℕ∞) := by
  obtain ⟨delta, hdepth⟩ := exists_depth_eq_natCast (A := A) (M := M)
  obtain ⟨hnt, hvanish⟩ := ext_depth_induction ω hω delta M hdepth
  exact ⟨delta, ⟨hnt, fun i hi ↦ not_lt.mp fun h ↦ hvanish (-(i : ℤ)) (by lia) hi⟩, hdepth⟩

end Dualizing
