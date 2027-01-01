/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/CohenMacaulayCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtCompletionComparison
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtSupportBound
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds

/-!
# Cohen–Macaulay modules and Ext into a dualizing complex

Let `A` be a Noetherian local ring with normalized dualizing complex `ω`.  A nonzero finite
`A`-module `M` is Cohen–Macaulay if and only if `Ext^i_A(M, ω)` is nonzero for at most one `i`; this
`i` is then `-dim Supp M`.

## Main results

* `Dualizing.isCohenMacaulay_iff_ext_concentrated`: `M` is Cohen–Macaulay if and only if
  `Ext^i(M, ω)` is nonzero for at most one `i` ([Stacks, Tag 0B5A]).

## Implementation notes

The equality of an integer `i` with the dimension of the support is the conjunction of `0 ≤ i` and
`Module.supportDim A M = i.toNat`.

## References

* [Stacks Project, Tag 0B5A](https://stacks.math.columbia.edu/tag/0B5A)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- `Ext^i_A(M, K)` for a module `M`. -/
private abbrev extAt {A : Type u} [CommRing A] {M : Type (max v u)}
    [AddCommGroup M] [Module A M] (K : DerivedCategory (ModuleCat.{max v u} A))
    (i : ℤ) :=
  DerivedCategory.Ext
    ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A M)) K i

/-- `Ext^0` of a module in degree `-d` is `Ext^{-d}` of the module. -/
private noncomputable def singleShiftExtLinearEquiv {A : Type u} [CommRing A]
    (E : Type (max v u)) [AddCommGroup E] [Module A E]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (d : ℕ) :
    DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) (-(d : ℤ))).obj
        (ModuleCat.of A E)) K 0 ≃ₗ[A] extAt (M := E) K (-(d : ℤ)) :=
  let T := shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) (d : ℤ)
  let e₁ : extAt (M := E) K (-(d : ℤ)) ≃ₗ[A] _ :=
    LinearEquiv.ofBijective (T.mapLinearMap A) ⟨T.map_injective, T.map_surjective⟩
  let e₂ := CategoryTheory.Linear.homCongr A
    (((DerivedCategory.singleFunctors (ModuleCat.{max v u} A)).shiftIso
      (d : ℤ) (-(d : ℤ)) 0 (by simp)).app (ModuleCat.of A E))
    (((shiftFunctorAdd' _ (-(d : ℤ)) (d : ℤ) 0 (by simp)).app K).symm)
  (e₁.trans e₂).symm

/-- If `M` is Cohen–Macaulay, `Ext^{-i}(M, K)` vanishes for `i ≠ dim Supp M`. -/
private theorem cm_imp_ext_concentrated
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (hcm : Module.IsCohenMacaulayAtMaximalIdeal A M) :
    ∀ i : ℤ,
      ¬ (0 ≤ i ∧ Module.supportDim A M = ((i.toNat : ℕ∞) : WithBot ℕ∞)) →
        Subsingleton (extAt (M := M) K (-i)) := by
  obtain ⟨d, hd, hdepth⟩ :=
    depth_eq_least_nonzero_negative_ext (M := M) K hK inferInstance
  have hdim : Module.supportDim A M = ((d : ℕ∞) : WithBot ℕ∞) := by
    change ((Module.depth A (IsLocalRing.maximalIdeal A) M : ℕ∞) : WithBot ℕ∞) = _ at hcm
    rw [hdepth] at hcm
    exact hcm.symm
  intro i hi
  classical
  refine not_nontrivial_iff_subsingleton.mp fun _ ↦ ?_
  have hb' : -(d : ℤ) ≤ -i ∧ -i ≤ 0 := by
    simpa using ext_degree_mem_Icc_of_nontrivial (M := M) K hK d hdim (-i) inferInstance
  have hipos : 0 ≤ i := by lia
  have hinat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hipos
  have hleast : d ≤ i.toNat := by
    apply hd.2
    simpa [extAt, hinat]
  exact hi ⟨hipos, by rw [show i.toNat = d by lia, hdim]⟩

/-- If `Ext^{-i}(M, K)` vanishes for `i ≠ dim Supp M`, it is nonzero in at most one degree. -/
private theorem ext_concentrated_imp_unique
    {A : Type u} [CommRing A] {M : Type (max v u)} [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hcon : ∀ n : ℤ,
      ¬ (0 ≤ n ∧ Module.supportDim A M = ((n.toNat : ℕ∞) : WithBot ℕ∞)) →
        Subsingleton (extAt (M := M) K (-n))) :
    ∀ i j : ℤ, Nontrivial (extAt (M := M) K i) →
      Nontrivial (extAt (M := M) K j) → i = j := by
  intro i j hi hj
  have cond (n : ℤ) (hn : Nontrivial (extAt (M := M) K n)) :
      0 ≤ -n ∧ Module.supportDim A M =
        (((-n).toNat : ℕ∞) : WithBot ℕ∞) := by
    by_contra h
    have hs := hcon (-n) h
    simp only [neg_neg] at hs
    exact not_nontrivial_iff_subsingleton.mpr hs hn
  obtain ⟨hi₀, hi₁⟩ := cond i hi
  obtain ⟨hj₀, hj₁⟩ := cond j hj
  have : (-i).toNat = (-j).toNat := by exact_mod_cast hi₁.symm.trans hj₁
  lia

/-- If `RHom(M, K)` is a module `E` in degree `-d`, then `M` is `Ext^{-d}(E, K)`. -/
private theorem nonempty_linearEquiv_ext_of_iso_single
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (E : ModuleCat.{max v u} A) (d : ℕ)
    (e : (dualizingDerivedHomFunctor A K).obj
        (.op ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A M))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) (-(d : ℤ))).obj E) :
    Nonempty (M ≃ₗ[A] extAt (M := E) K (-(d : ℤ))) := by
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A M)
  let m : CoherentDerivedCategory A := ⟨X, moduleFinite_homology_singleFunctor M⟩
  let eM : X ≅ (dualizingDerivedHomFunctor A K).obj
      (.op ((dualizingDerivedHomFunctor A K).obj (.op X))) :=
    (ObjectProperty.ι _).mapIso ((coherentDerivedBidualityIso A K hK).app m)
  let eMod := (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{max v u} A) 0).symm.app (ModuleCat.of A M) ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).mapIso
      (eM ≪≫ ((dualizingDerivedHomFunctor A K).mapIso e.op).symm)
  exact ⟨(eMod.toLinearEquiv.trans (extDerivedHomLinearEquiv A K 0 _).symm).trans
    (singleShiftExtLinearEquiv E K d)⟩

/-- If `Ext(M, K)` is nonzero in degree `-d` only, the support of `M` has dimension at most `d`. -/
private theorem supportDim_le_of_ext_concentrated
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsNormalizedDualizingComplex K) (d : ℕ)
    (hd : Nontrivial (extAt (M := M) K (-(d : ℤ))))
    (h : ∀ j : ℤ, j ≠ -(d : ℤ) → Subsingleton (extAt (M := M) K j)) :
    Module.supportDim A M ≤ ((d : ℕ∞) : WithBot ℕ∞) := by
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A M)
  let D := (dualizingDerivedHomFunctor A K).obj (.op X)
  let E := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) (-(d : ℤ))).obj D
  obtain ⟨eD⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero D (-(d : ℤ))
    fun j hj ↦ ModuleCat.isZero_iff_subsingleton.mpr
      (have := h j hj; (extDerivedHomLinearEquiv A K j X).symm.toEquiv.subsingleton)
  have : Module.Finite A E := dualizingDerivedHom_finiteCohomology A K hK.1 X
    (moduleFinite_homology_singleFunctor M) (-(d : ℤ))
  have : Nontrivial E := (extDerivedHomLinearEquiv A K (-(d : ℤ)) X).symm.toEquiv.nontrivial
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_of_iso_single K hK.1 E d eD
  rw [Module.supportDim_eq_of_equiv e]
  simpa using supportDim_ext_le_neg_degree K E hK (-(d : ℤ))

/-- A module whose `Ext` into a normalized dualizing complex is nonzero in at most one degree is
Cohen–Macaulay. -/
private theorem ext_unique_imp_cm
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (hunique : ∀ i j : ℤ,
      Nontrivial (extAt (M := M) K i) →
      Nontrivial (extAt (M := M) K j) → i = j) :
    Module.IsCohenMacaulayAtMaximalIdeal A M := by
  obtain ⟨d, hd, hdepth⟩ :=
    depth_eq_least_nonzero_negative_ext (M := M) K hK inferInstance
  have hdimle := supportDim_le_of_ext_concentrated K hK d hd.1 fun j hj ↦
    not_nontrivial_iff_subsingleton.mp fun h ↦ hj (hunique j _ h hd.1)
  change ((Module.depth A (IsLocalRing.maximalIdeal A) M : ℕ∞) : WithBot ℕ∞) =
    Module.supportDim A M
  refine le_antisymm (mod_cast Module.depth_le_supportDim A (IsLocalRing.maximalIdeal A) M
    (Module.maximalIdeal_smul_top_ne_top M)) ?_
  rwa [hdepth]

/-- **Stacks Project, Tag 0B5A.** Let `M` be a nonzero finite module over a Noetherian local ring
with normalized dualizing complex `K`.  Equivalent are: `M` is Cohen–Macaulay; `Ext^i(M, K)` is
nonzero for at most one `i`; `Ext^{-i}(M, K)` vanishes for `i ≠ dim Supp M`. -/
@[stacks 0B5A "cm_criterion"]
theorem isCohenMacaulay_iff_ext_concentrated
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    List.TFAE [
      Module.IsCohenMacaulayAtMaximalIdeal A M,
      ∀ i j : ℤ,
        Nontrivial (DerivedCategory.Ext
          ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
            (ModuleCat.of A M)) K i) →
        Nontrivial (DerivedCategory.Ext
          ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
            (ModuleCat.of A M)) K j) → i = j,
      ∀ i : ℤ,
        ¬ (0 ≤ i ∧ Module.supportDim A M = ((i.toNat : ℕ∞) : WithBot ℕ∞)) →
          Subsingleton (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
              (ModuleCat.of A M)) K (-i))] := by
  tfae_have 1 → 3 := cm_imp_ext_concentrated K hK
  tfae_have 3 → 2 := ext_concentrated_imp_unique K
  tfae_have 2 → 1 := ext_unique_imp_cm K hK
  tfae_finish

end Dualizing
