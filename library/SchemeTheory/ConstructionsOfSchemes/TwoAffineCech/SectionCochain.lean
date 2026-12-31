/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/SectionCochain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.ConstructionsOfSchemes.TwoAffineCech.AffineModel
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections

/-!
# Global sections as Čech cocycles

Let `X` be a scheme over `Spec A` with two opens `U_i` and `F` a module on `X`. A global section of
`F` gives an alternating Čech cochain of degree `0` with differential `0`. If the opens cover `X`,
then this is a bijection with the cocycles. It is compatible with base change to a field.

## Main definitions

* `DCAG.TwoAffineCech.sectionCochain`: the cochain given by a global section.
* `DCAG.TwoAffineCech.sectionCocycle`: the same cochain as an element of the kernel of the
  differential.

## Main results

* `DCAG.TwoAffineCech.sectionCochain_injective`, `DCAG.TwoAffineCech.exists_sectionCocycle_eq`: the
  bijection with the cocycles.
* `DCAG.TwoAffineCech.cochainBaseChange_sectionCochain`: the compatibility with inverse images.
* `DCAG.TwoAffineCech.pullbackGlobalSections_ne_zero_of_tmul_ne_zero`,
  `DCAG.TwoAffineCech.tmul_ne_zero_of_pullbackGlobalSections_ne_zero`: the vanishing of a section on
  a fibre.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u

namespace DCAG.TwoAffineCech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (U : Cover.{u} → X.Opens) (F : X.Modules)

/-- The Čech cochain of degree `0` with values `s|_{U i}` given by a global section `s`. -/
def sectionCochain (s : Γ(F, ⊤)) : CechCochains.Cochain U F.presheaf 0 :=
  fun _ ↦ F.presheaf.map (homOfLE le_top).op s

/-- The cochain given by a global section is alternating. -/
theorem sectionCochain_isAlternating (s : Γ(F, ⊤)) :
    CechCochains.IsAlternating U F.presheaf (sectionCochain U F s) := by
  exact ⟨fun i hi ↦ (hi fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b).elim,
    fun i a b hab ↦ (hab (Subsingleton.elim (α := Fin 1) a b)).elim⟩

/-- The alternating cochain of degree `0` given by a global section. -/
def sectionAlt (s : Γ(F, ⊤)) : (DCAG.Cech.alternatingCechModuleComplex f U F).X 0 :=
  ⟨sectionCochain U F s, sectionCochain_isAlternating U F s⟩

/-- The differential of the cochain given by a global section is `0`. -/
theorem cechD_sectionAlt (s : Γ(F, ⊤)) : cechD f U F (sectionAlt f U F s) = 0 := by
  apply Subtype.ext
  funext i
  change ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) •
      CechCochains.restr F.presheaf (CechCochains.inter_le_omit U i j)
        (F.presheaf.map (homOfLE le_top).op s) = 0
  rw [Fin.sum_univ_two]
  simp only [CechCochains.restr, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  exact add_neg_cancel _

/-- The cochain given by an alternating cochain of degree `0`. -/
def altCochain (x : (DCAG.Cech.alternatingCechModuleComplex f U F).X 0) :
    CechCochains.Cochain U F.presheaf 0 :=
  x.1

/-- An alternating cochain of degree `0` is determined by its cochain. -/
theorem altCochain_injective : Function.Injective (altCochain f U F) :=
  fun _ _ h ↦ Subtype.ext h

/-- The cochain of the alternating cochain `0` is `0`. -/
theorem altCochain_zero : altCochain f U F 0 = 0 := rfl

/-- The element of the kernel of the Čech differential given by a global section. -/
def sectionCocycle (s : Γ(F, ⊤)) : LinearMap.ker (cechD f U F) :=
  ⟨sectionAlt f U F s, cechD_sectionAlt f U F s⟩

/-- The cochain given by the section `0` is `0`. -/
theorem sectionCochain_zero : sectionCochain U F 0 = 0 :=
  funext fun _ ↦ map_zero _

/-- The intersection of a family of one open is this open. -/
private theorem inter_const_eq (i : Cover.{u}) :
    CechCochains.inter U (fun _ : Fin (0 + 1) ↦ i) = U i := by
  simp [CechCochains.inter]

/-- If the opens cover `X`, then a global section with cochain `0` is `0`. -/
theorem eq_zero_of_sectionCochain_eq_zero (hU : (⊤ : X.Opens) = ⨆ i, U i) (s : Γ(F, ⊤))
    (h : sectionCochain U F s = 0) : s = 0 := by
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
    (fun i ↦ CechCochains.inter U (fun _ : Fin (0 + 1) ↦ i)) ⊤ (fun i ↦ homOfLE le_top)
    (hU.le.trans (iSup_mono fun i ↦ (inter_const_eq U i).ge)) _ _ fun i ↦ ?_
  rw [map_zero]
  exact congrFun h (fun _ ↦ i)

/-- If the opens cover `X`, then a global section is determined by its cochain. -/
theorem sectionCochain_injective (hU : (⊤ : X.Opens) = ⨆ i, U i) :
    Function.Injective (sectionCochain U F) := by
  intro s t h
  rw [← sub_eq_zero]
  refine eq_zero_of_sectionCochain_eq_zero U F hU _ ?_
  funext i
  change F.presheaf.map _ (s - t) = 0
  rw [map_sub]
  exact sub_eq_zero.2 (congrFun h i)

/-- The cochain given by a global section is `A`-linear in the section. -/
theorem sectionCochain_smul (a : A) (s : Γ(F, ⊤)) :
    letI := DCAG.Cech.cochainModule f U F 0
    sectionCochain U F ((DCAG.Cech.baseRingHom f ⊤).hom a • s) =
      a • sectionCochain U F s := by
  let := DCAG.Cech.cochainModule f U F 0
  funext i
  exact (Scheme.Modules.map_smul F _ _ s).trans
    ((congrArg (fun r ↦ r • sectionCochain U F s i) (DCAG.Cech.map_baseRingHom_apply _ _ _)).trans
      (DCAG.Cech.cochain_smul_apply _ _ _ _ _ _ _).symm)

/-- The restrictions of the values of a cochain at equal indices are equal. -/
private theorem restr_congr (c : CechCochains.Cochain U F.presheaf 0)
    {i₁ i₂ : Fin (0 + 1) → Cover.{u}} (h : i₁ = i₂) {W : X.Opens}
    (h₁ : W ≤ CechCochains.inter U i₁) (h₂ : W ≤ CechCochains.inter U i₂) :
    CechCochains.restr F.presheaf h₁ (c i₁) = CechCochains.restr F.presheaf h₂ (c i₂) := by
  subst h
  rfl

/-- The intersection of two of the opens lies in the intersection of the family of the two. -/
private theorem inter_inf_inter_le (i j : Cover.{u}) :
    CechCochains.inter U (fun _ : Fin (0 + 1) ↦ i) ⊓
      CechCochains.inter U (fun _ : Fin (0 + 1) ↦ j) ≤ CechCochains.inter U ![i, j] := by
  rw [inter_const_eq, inter_const_eq]
  refine le_iInf (Fin.cases inf_le_left fun k ↦ ?_)
  rw [Subsingleton.elim (α := Fin 1) k 0]
  exact inf_le_right

/-- The values of a cocycle of degree `0` agree on the intersections of the opens. -/
private theorem isCompatible_of_mem_ker (c : LinearMap.ker (cechD f U F)) :
    TopCat.Presheaf.IsCompatible F.presheaf
      (fun i ↦ CechCochains.inter U (fun _ : Fin (0 + 1) ↦ i))
      (fun i ↦ altCochain f U F c.1 (fun _ ↦ i)) := by
  obtain ⟨⟨c, hc⟩, hd⟩ := c
  let V : Cover.{u} → X.Opens := fun i ↦ CechCochains.inter U (fun _ : Fin (0 + 1) ↦ i)
  have hV : ∀ i, V i = U i := inter_const_eq U
  intro i j
  let t : Fin 2 → Cover.{u} := ![i, j]
  have h := congrFun (congrArg Subtype.val hd) t
  change ∑ j' : Fin 2, ((-1 : ℤ) ^ (j' : ℕ)) • CechCochains.restr F.presheaf
    (CechCochains.inter_le_omit U t j') (c (t ∘ j'.succAbove)) = 0 at h
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h
  have hj : CechCochains.inter U t ≤ V j := (iInf_le (fun k ↦ U (t k)) 1).trans (hV j).ge
  have hi : CechCochains.inter U t ≤ V i := (iInf_le (fun k ↦ U (t k)) 0).trans (hV i).ge
  have e0 := restr_congr U F c (i₁ := t ∘ (0 : Fin 2).succAbove) (i₂ := fun _ ↦ j)
      (funext fun x ↦ by
      rw [Subsingleton.elim (α := Fin 1) x 0]
      rfl) (CechCochains.inter_le_omit U t 0) hj
  have e1 := restr_congr U F c (i₁ := t ∘ (1 : Fin 2).succAbove) (i₂ := fun _ ↦ i)
      (funext fun x ↦ by
      rw [Subsingleton.elim (α := Fin 1) x 0]
      rfl) (CechCochains.inter_le_omit U t 1) hi
  rw [e0, e1, add_neg_eq_zero] at h
  have h' := congrArg (CechCochains.restr F.presheaf (inter_inf_inter_le U i j)) h
  rw [CechCochains.restr_restr, CechCochains.restr_restr] at h'
  exact h'.symm

/-- If the opens cover `X`, then every cocycle of degree `0` is given by a global section. -/
theorem exists_sectionCocycle_eq (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (c : LinearMap.ker (cechD f U F)) : ∃ s : Γ(F, ⊤), sectionCocycle f U F s = c := by
  obtain ⟨⟨c, hc⟩, hd⟩ := c
  let V : Cover.{u} → X.Opens := fun i ↦ CechCochains.inter U (fun _ : Fin (0 + 1) ↦ i)
  have hV : ∀ i, V i = U i := inter_const_eq U
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) V ⊤
    (fun _ ↦ homOfLE le_top) (hU.le.trans (iSup_mono fun i ↦ (hV i).ge))
    (fun i ↦ c (fun _ ↦ i)) (isCompatible_of_mem_ker f U F ⟨⟨c, hc⟩, hd⟩)
  refine ⟨s, Subtype.ext (Subtype.ext ?_)⟩
  funext i
  have hgen : ∀ (i' : Fin (0 + 1) → Cover.{u}) (j : Cover.{u}), i' = (fun _ ↦ j) →
      F.presheaf.map (homOfLE le_top).op s = c i' := by
    rintro _ j rfl
    exact hs j
  exact hgen i (i 0) (funext fun x ↦ by rw [Subsingleton.elim (α := Fin 1) x 0])

section BaseChange

/-- Two composites of restrictions between the same opens are equal. -/
theorem presheaf_map_map_eq {Y : Scheme.{u}} (P : Y.Opensᵒᵖ ⥤ Ab.{u}) {V₁ V₂ V₂' V₃ : Y.Opensᵒᵖ}
    (a : V₁ ⟶ V₂) (b : V₂ ⟶ V₃) (c : V₁ ⟶ V₂') (d : V₂' ⟶ V₃) (x : P.obj V₁) :
    P.map b (P.map a x) = P.map d (P.map c x) := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, Subsingleton.elim (a ≫ b) (c ≫ d)]

variable {X' : Scheme.{u}} (g : X' ⟶ X)

/-- The cochain given by the inverse image of a section is the inverse image of the cochain. -/
theorem cochainBaseChange_sectionCochain (s : Γ(F, ⊤)) :
    DCAG.Cech.cochainBaseChange g U (fun i ↦ g ⁻¹ᵁ U i) (Equiv.refl _) F (fun _ ↦ rfl) 0
        (sectionCochain U F s) =
      sectionCochain (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj F)
        (pullbackGlobalSections g F s) := by
  funext i
  have key := congr($(DCAG.Cech.map_comp_pullbackSections g F
    (le_top : CechCochains.inter U ((Equiv.refl Cover.{u}) ∘ i) ≤ ⊤)) s)
  simp only [ConcreteCategory.comp_apply] at key
  change CechCochains.restr _ _ (DCAG.Cech.pullbackSections g F _
    (F.presheaf.map (homOfLE le_top).op s)) = _
  rw [key]
  simp only [CechCochains.restr, sectionCochain, pullbackGlobalSections]
  exact presheaf_map_map_eq _ _ _ _ _ _

end BaseChange

section Fibre

variable {A K : Type u} [CommRing A] [Field K] (φ : A →+* K) {X X' : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of K)) (g : X' ⟶ X)
  (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
  (U : Cover.{u} → X.Opens) (F : X.Modules) [IsSeparated f] [F.IsQuasicoherent]
  (hUaff : ∀ i, IsAffineOpen (U i))

include hsq hUaff in
/-- The cochain given by the inverse image of a section on `X_K` is the image of `1 ⊗ s`, for `s`
the cochain of the section, under the base-change isomorphism. -/
theorem baseChangeEquiv_zero_one_tmul_sectionAlt (s : Γ(F, ⊤)) :
    letI : Algebra A K := φ.toAlgebra
    altCochain f' (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj F)
        (baseChangeEquiv φ f f' g hsq U F hUaff 0 ((1 : K) ⊗ₜ[A] sectionAlt f U F s)) =
      sectionCochain (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj F)
        (pullbackGlobalSections g F s) := by
  let : Algebra A K := φ.toAlgebra
  have h := DCAG.Cech.alternatingCechModuleObjBaseChangeIso_hom_one_tmul g U
    (fun i ↦ g ⁻¹ᵁ U i) (Equiv.refl _) F (fun _ ↦ rfl) φ f f'
    (DCAG.Cech.baseRingHom_comp_app φ f f' g hsq) hsq hUaff 0 (sectionAlt f U F s)
  exact (congrArg Subtype.val h).trans (cochainBaseChange_sectionCochain U F g s)

include hsq hUaff in
/-- Let the Čech differential be surjective with flat target. If the cocycle `s` of a global section
has `1 ⊗ s ≠ 0` in the base change to `K` of the kernel, then the inverse image of the section on
`X_K` is not `0`. -/
theorem pullbackGlobalSections_ne_zero_of_tmul_ne_zero
    [Module.Flat A ((DCAG.Cech.alternatingCechModuleComplex f U F).X 1)]
    (hd : Function.Surjective (cechD f U F)) (s : Γ(F, ⊤))
    (hne : letI : Algebra A K := φ.toAlgebra
      (1 : K) ⊗ₜ[A] sectionCocycle f U F s ≠ 0) :
    pullbackGlobalSections g F s ≠ 0 := by
  let : Algebra A K := φ.toAlgebra
  intro h0
  apply hne
  have hc := baseChangeEquiv_zero_one_tmul_sectionAlt φ f f' g hsq U F hUaff s
  rw [h0, sectionCochain_zero] at hc
  have h1 : (1 : K) ⊗ₜ[A] sectionAlt f U F s = 0 := by
    apply (baseChangeEquiv φ f f' g hsq U F hUaff 0).injective
    rw [map_zero]
    exact altCochain_injective _ _ _ hc
  refine (DCAG.TwoTermComplex.baseChangeKerEquiv _ hd K).injective (Subtype.ext ?_)
  rw [map_zero, DCAG.TwoTermComplex.baseChangeKerEquiv_tmul]
  exact h1

include hsq hUaff in
/-- If the inverse image of a global section on `X_K` is not `0`, then its cocycle `s` has
`1 ⊗ s ≠ 0` in the base change to `K` of the kernel. -/
theorem tmul_ne_zero_of_pullbackGlobalSections_ne_zero (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (s : Γ(F, ⊤)) (hne : pullbackGlobalSections g F s ≠ 0) :
    letI : Algebra A K := φ.toAlgebra
    (1 : K) ⊗ₜ[A] sectionCocycle f U F s ≠ 0 := by
  let : Algebra A K := φ.toAlgebra
  intro h
  apply hne
  refine eq_zero_of_sectionCochain_eq_zero (fun i ↦ g ⁻¹ᵁ U i) _
    (top_eq_iSup_preimage g U hU) _ ?_
  rw [← baseChangeEquiv_zero_one_tmul_sectionAlt φ f f' g hsq U F hUaff s]
  have h0 : (1 : K) ⊗ₜ[A] sectionAlt f U F s = 0 := by
    have := congrArg ((LinearMap.ker (cechD f U F)).subtype.baseChange K) h
    rwa [LinearMap.baseChange_tmul, map_zero] at this
  rw [h0, map_zero, altCochain_zero]

end Fibre

end DCAG.TwoAffineCech
