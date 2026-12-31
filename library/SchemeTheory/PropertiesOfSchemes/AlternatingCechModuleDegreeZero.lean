/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AlternatingCechModuleDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechDegreeZero.Augmentation
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleBaseChange

/-!
# Sections as alternating Čech cocycles of degree zero

Let `f : X ⟶ Spec A` be a scheme over a ring, `F` a module and `U : I → X.Opens` opens contained in
`W`.

## Main definitions

* `DCAG.Cech.sectionsToAlternatingₗ`: the restriction of sections over `W` to the `U i`, as a linear
  map to the alternating Čech cochains of degree zero

## Main results

* `DCAG.Cech.sectionsToAlternatingₗ_injective`, `DCAG.Cech.range_sectionsToAlternatingₗ`: if the
  `U i` cover `W`, then this map is injective, and its image is the kernel of the differential.
* `DCAG.Cech.alternatingCochainBaseChangeₗ_sectionsToAlternatingₗ`: it commutes with base change.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.Cech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} (U : I → X.Opens) (F : X.Modules) {W : X.Opens} (hUW : ∀ i, U i ≤ W)

/-- If every `U i` lies in `W`, then so does the intersection over a tuple with one entry. -/
theorem inter_le_of_le (hUW : ∀ i, U i ≤ W) (i : Fin 1 → I) : CechCochains.inter U i ≤ W :=
  (iInf_le _ 0).trans (hUW (i 0))

/-- The restrictions of a section over `W` to the `U i`, as a cochain of degree zero. -/
def toCochainZero (s : Γ(F, W)) : CechCochains.Cochain U F.presheaf 0 :=
  fun i ↦ CechCochains.restr F.presheaf (inter_le_of_le U hUW i) s

/-- The cochain `toCochainZero U F hUW s` is alternating. -/
theorem toCochainZero_isAlternating (s : Γ(F, W)) :
    CechCochains.IsAlternating U F.presheaf (toCochainZero U F hUW s) :=
  ⟨fun i hi ↦ absurd (fun a b _ ↦ Fin.ext (by have := a.2; have := b.2; lia)) hi,
    fun _ a b hab ↦ absurd (Fin.ext (by have := a.2; have := b.2; lia)) hab⟩

/-- The restrictions of a section over `W` to the `U i`, as a linear map to the alternating Čech
cochains of degree zero. -/
def sectionsToAlternatingₗ :
    letI := sectionsModule f F W
    letI := cochainModule f U F 0
    Γ(F, W) →ₗ[A] alternatingSubmodule f U F 0 :=
  letI := sectionsModule f F W
  letI := cochainModule f U F 0
  { toFun := fun s ↦ ⟨toCochainZero U F hUW s, by exact toCochainZero_isAlternating U F hUW s⟩
    map_add' := fun s t ↦ Subtype.ext (funext fun i ↦ map_add _ s t)
    map_smul' := fun a s ↦ Subtype.ext (funext fun i ↦ by
      rw [RingHom.id_apply, Submodule.coe_smul, cochain_smul_apply]
      change (F.presheaf.map (homOfLE (inter_le_of_le U hUW i)).op).hom
          ((baseRingHom f W).hom a • s) =
        (baseRingHom f (CechCochains.inter U i)).hom a •
          (F.presheaf.map (homOfLE (inter_le_of_le U hUW i)).op).hom s
      rw [Scheme.Modules.map_smul, map_baseRingHom_apply]) }

/-- The value of `sectionsToAlternatingₗ` at `i` is restriction to `U (i 0)`. -/
@[simp]
theorem sectionsToAlternatingₗ_apply_coe (s : Γ(F, W)) (i : Fin 1 → I) :
    (sectionsToAlternatingₗ f U F hUW s : CechCochains.Cochain U F.presheaf 0) i =
      CechCochains.restr F.presheaf (inter_le_of_le U hUW i) s :=
  rfl

/-- If the `U i` cover `W`, then so do the intersections over tuples with one entry. -/
private theorem le_iSup_inter_of_le_iSup (hcov : W ≤ ⨆ i, U i) :
    W ≤ ⨆ i : Fin 1 → I, CechCochains.inter U i := by
  intro x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hcov hx)
  refine Opens.mem_iSup.2 ⟨fun _ ↦ j, ?_⟩
  simpa [CechCochains.inter] using hj

variable (hcov : W ≤ ⨆ i, U i)

include hcov in
/-- If the `U i` cover `W`, then a section over `W` is determined by its restrictions. -/
theorem sectionsToAlternatingₗ_injective :
    Function.Injective (sectionsToAlternatingₗ f U F hUW) := by
  intro s s' h
  refine DCAG.Cohomology.CechZero.eq_of_res_eq F.presheaf F.isSheaf
    (fun i : Fin 1 → I ↦ CechCochains.inter U i) W (inter_le_of_le U hUW)
    (le_iSup_inter_of_le_iSup U hcov) s s' fun i ↦ congrFun (congrArg Subtype.val h) i

/-- The values of a cochain at equal tuples have the same restrictions. -/
theorem restr_cochain_congr {p : ℕ} (t : CechCochains.Cochain U F.presheaf p)
    {i i' : Fin (p + 1) → I} (h : i = i') {O : X.Opens} (h₁ : O ≤ CechCochains.inter U i)
    (h₂ : O ≤ CechCochains.inter U i') :
    CechCochains.restr F.presheaf h₁ (t i) = CechCochains.restr F.presheaf h₂ (t i') := by
  subst h
  rfl

/-- The values of a cocycle of degree zero agree on every open in two of the intersections. -/
private theorem restr_eq_restr_of_cechD_eq_zero (t : CechCochains.Cochain U F.presheaf 0)
    (hd : ∀ j : Fin 2 → I, CechCochains.cechD U F.presheaf 0 t j = 0)
    (O : X.Opens) (i i' : Fin 1 → I) (h₁ : O ≤ CechCochains.inter U i)
    (h₂ : O ≤ CechCochains.inter U i') :
    CechCochains.restr F.presheaf h₁ (t i) = CechCochains.restr F.presheaf h₂ (t i') := by
  let j : Fin 2 → I := ![i 0, i' 0]
  have hO : O ≤ CechCochains.inter U j := by
    refine le_iInf fun k ↦ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · exact h₁.trans (iInf_le _ 0)
    · rw [Fin.fin_one_eq_zero k]
      exact h₂.trans (iInf_le _ 0)
  have h0 : j ∘ (0 : Fin 2).succAbove = i' := funext fun k ↦ Fin.fin_one_eq_zero k ▸ rfl
  have h1 : j ∘ (1 : Fin 2).succAbove = i := funext fun k ↦ Fin.fin_one_eq_zero k ▸ rfl
  have e := congrArg (CechCochains.restr F.presheaf hO) (hd j)
  change CechCochains.restr F.presheaf hO (∑ k : Fin 2, ((-1 : ℤ) ^ (k : ℕ)) •
    CechCochains.restr F.presheaf (CechCochains.inter_le_omit U j k)
      (t (j ∘ k.succAbove))) = CechCochains.restr F.presheaf hO 0 at e
  rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, CechCochains.restr_restr,
    CechCochains.restr_restr, map_zero, restr_cochain_congr U F t h0 _ h₂,
    restr_cochain_congr U F t h1 _ h₁] at e
  symm
  simpa [sub_eq_zero, neg_one_zsmul, ← sub_eq_add_neg] using e

include hcov in
/-- If the `U i` cover `W`, then the image of `sectionsToAlternatingₗ` is the kernel of the
differential. -/
theorem range_sectionsToAlternatingₗ :
    letI := sectionsModule f F W
    letI := cochainModule f U F 0
    letI := cochainModule f U F 1
    LinearMap.range (sectionsToAlternatingₗ f U F hUW) =
      LinearMap.ker (alternatingCechModuleD f U F 0) := by
  let := sectionsModule f F W
  let := cochainModule f U F 0
  let := cochainModule f U F 1
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    rw [LinearMap.mem_ker]
    refine Subtype.ext (funext fun i ↦ ?_)
    change ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • CechCochains.restr F.presheaf
      (CechCochains.inter_le_omit U i j)
        (CechCochains.restr F.presheaf (inter_le_of_le U hUW (i ∘ j.succAbove)) s) = 0
    rw [Fin.sum_univ_two, CechCochains.restr_restr, CechCochains.restr_restr]
    simp
  · intro ht
    rw [LinearMap.mem_ker] at ht
    obtain ⟨s, hs, -⟩ := DCAG.Cohomology.CechZero.existsUnique_glue F.presheaf F.isSheaf
      (fun i : Fin 1 → I ↦ CechCochains.inter U i) W (inter_le_of_le U hUW)
      (le_iSup_inter_of_le_iSup U hcov) t.1
      (restr_eq_restr_of_cechD_eq_zero U F t.1 fun j ↦ congrFun (congrArg Subtype.val ht) j)
    exact ⟨s, Subtype.ext (funext hs)⟩

section BaseChange

variable {X' : Scheme.{u}} (g : X' ⟶ X) {I' : Type u} (U' : I' → X'.Opens) (e : I' ≃ I)
  (hU' : ∀ i, U' i = g ⁻¹ᵁ U (e i)) {A' : Type u} [CommRing A'] (φ : A →+* A')
  (f' : X' ⟶ Spec (.of A'))
  (hbase : ∀ W : X.Opens,
    baseRingHom f W ≫ g.app W = CommRingCat.ofHom φ ≫ baseRingHom f' (g ⁻¹ᵁ W))

include hUW hU' in
/-- If `U' i` is the preimage of `U (e i)` for all `i`, then it lies in the preimage of `W`. -/
theorem preimage_le_of_le (i : I') : U' i ≤ g ⁻¹ᵁ W :=
  (hU' i).le.trans (Scheme.Hom.preimage_mono g (hUW (e i)))

/-- The base change of the restrictions of a section over `W` are the restrictions of its
pullback. -/
theorem alternatingCochainBaseChangeₗ_sectionsToAlternatingₗ (s : Γ(F, W)) :
    alternatingCochainBaseChangeₗ g U U' e F hU' φ f f' hbase 0
        (sectionsToAlternatingₗ f U F hUW s) =
      sectionsToAlternatingₗ f' U' ((Scheme.Modules.pullback g).obj F)
        (preimage_le_of_le U hUW g U' e hU') (pullbackSections g F W s) :=
  Subtype.ext <| funext fun i ↦ pullbackSections_restr g F (inter_le_of_le U hUW (e ∘ i))
    (inter_le_of_le U' (preimage_le_of_le U hUW g U' e hU') i)
    (inter_eq_preimage g U U' e hU' i).le s

end BaseChange

end DCAG.Cech
