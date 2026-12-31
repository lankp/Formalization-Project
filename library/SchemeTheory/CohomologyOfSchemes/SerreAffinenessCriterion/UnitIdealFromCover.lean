/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/UnitIdealFromCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafSections
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.SectionOfTop
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.LongExactSequence
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects

/-!
# Functions that cover a scheme generate the unit ideal

Let `X` be a scheme with `H¹(X, ℐ) = 0` for all quasi-coherent sheaves of ideals `ℐ`, and
`r₁, …, r_n` global functions whose `X_{r_i}` cover `X`.  Then the `r_i` generate the unit ideal.

The homomorphism `𝒪_Xⁿ ⟶ 𝒪_X` given by the `r_i` is an epimorphism.  Its kernel has quasi-coherent
subquotients that are ideals, so its first cohomology vanishes, and the function `1` lifts to a
global section of `𝒪_Xⁿ`.

## Main results

* `DCAG.SerreCriterion.isZero_hgroup_one_subobject_free`: the first cohomology of quasi-coherent
  submodules of `𝒪_Xⁿ` vanishes.
* `DCAG.SerreCriterion.epi_freeHomEquiv_symm_sectionOfTop`: the epimorphism.
* `DCAG.SerreCriterion.span_eq_top_of_forall_mem_basicOpen`: the `r_i` generate the unit ideal.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XF
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe v u u'

namespace DCAG.SerreCriterion

/-! ### Global sections -/

section GlobalSection

variable {Z : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology ↥Z) RingCat.{u})

/-- The restriction of a global section `t` of the structure sheaf, multiplied by `a`, is `a t`. -/
theorem smul_sectionOfTop_eval (t : ToType ((SheafOfModules.unit R).val.obj (op ⊤)))
    (U : Opens ↥Z) (a : ToType (R.obj.obj (op U))) :
    a • (DCAG.PresheafOfModules.sectionOfTop (SheafOfModules.unit R).val t).eval (op U) =
      (a * R.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op
        (t : ToType (R.obj.obj (op ⊤))) : ToType (R.obj.obj (op U))) := rfl

end GlobalSection

/-! ### Free modules -/

section Free

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free module on one element is the structure sheaf. -/
def freeFinOneIso :
    SheafOfModules.free (R := R) (ULift.{u} (Fin 1)) ≅ SheafOfModules.unit R :=
  DCAG.SheafOfModules.Invertible.freeUniqueIso (R := R) _

variable [HasSheafify J AddCommGrpCat.{u}]

/-- The free module on `n + 1` elements is the direct sum of that on `n` elements and the structure
sheaf. -/
def freeFinSuccIso (n : ℕ) :
    SheafOfModules.free (R := R) (ULift.{u} (Fin n)) ⊞ SheafOfModules.unit R ≅
      SheafOfModules.free (R := R) (ULift.{u} (Fin (n + 1))) :=
  biprod.mapIso (Iso.refl _)
      (DCAG.SheafOfModules.Invertible.freeUniqueIso (R := R) PUnit.{u + 1}).symm ≪≫
    biprod.isoCoprod _ _ ≪≫ SheafOfModules.freeSumIso _ _ ≪≫
      (SheafOfModules.freeFunctor (R := R)).mapIso
        ((Equiv.sumCongr Equiv.ulift (Equiv.ofUnique PUnit.{u + 1} (Fin 1))).trans
          (finSumFinEquiv.trans Equiv.ulift.symm)).toIso

end Free

/-! ### Subobjects of a direct sum -/

/-- A morphism that composes to zero with the map of `p` to its image composes to zero with `p`. -/
theorem comp_eq_zero_of_comp_factorThruImageSubobject {C : Type u'} [Category.{v} C] [Abelian C]
    {A B Z : C} (p : A ⟶ B) {v : Z ⟶ A} (hv : v ≫ factorThruImageSubobject p = 0) :
    v ≫ p = 0 := by
  rw [← imageSubobject_arrow_comp p, ← Category.assoc, hv, zero_comp]

/-- Let `I ⊆ A ⊞ B`.  The kernel of the projection of `I` to `B` maps injectively to `A`. -/
theorem mono_arrow_comp_fst {C : Type u'} [Category.{v} C] [Abelian C] {A B : C}
    (I : Subobject (A ⊞ B)) :
    Mono (kernel.ι (factorThruImageSubobject (I.arrow ≫ biprod.snd)) ≫
      I.arrow ≫ biprod.fst) := by
  have h0 : kernel.ι (factorThruImageSubobject (I.arrow ≫ biprod.snd)) ≫
      (I.arrow ≫ biprod.snd) = 0 :=
    comp_eq_zero_of_comp_factorThruImageSubobject _ (kernel.condition _)
  rw [Preadditive.mono_iff_cancel_zero]
  intro Z v hv
  refine (cancel_mono (kernel.ι (factorThruImageSubobject (I.arrow ≫ biprod.snd)))).1
    ((cancel_mono I.arrow).1 (biprod.hom_ext _ _ ?_ ?_))
  · simpa only [Category.assoc, zero_comp] using hv
  · simp only [Category.assoc, zero_comp, h0, comp_zero]

/-! ### Submodules of free modules -/

variable {X : Scheme.{u}}

/-- If `H¹` vanishes on the quasi-coherent submodules of `M`, then it vanishes on every
quasi-coherent module with a monomorphism into `M`. -/
private theorem isZero_hgroup_one_of_mono {M K : SheafOfModules.{u} X.ringCatSheaf} (g : K ⟶ M)
    [Mono g] (hK : K.IsQuasicoherent)
    (hM : ∀ J : Subobject M, (Subobject.underlying.obj J).IsQuasicoherent →
      IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 1 K) :=
  have heq := Subobject.underlyingIso g
  (hM (Subobject.mk g)
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso heq.symm hK)).of_iso
    ((Hfunctor X.ringCatSheaf ⊤ 1).mapIso heq.symm)

/-- If `H¹` vanishes on the quasi-coherent submodules of `M` and of `𝒪_X`, then it vanishes on those
of `M ⊞ 𝒪_X`. -/
theorem isZero_hgroup_one_subobject_biprod
    (hH₁ : ∀ J : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj J).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J)))
    (M : SheafOfModules.{u} X.ringCatSheaf) [M.IsQuasicoherent]
    (hM : ∀ J : Subobject M, (Subobject.underlying.obj J).IsQuasicoherent →
      IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J)))
    (I : Subobject (M ⊞ SheafOfModules.unit X.ringCatSheaf))
    (hI : (Subobject.underlying.obj I).IsQuasicoherent) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj I)) := by
  have hu : Mono (kernel.ι (factorThruImageSubobject (I.arrow ≫ biprod.snd)) ≫
    I.arrow ≫ biprod.fst) := mono_arrow_comp_fst I
  have hS : (ShortComplex.mk (kernel.ι (factorThruImageSubobject (I.arrow ≫ biprod.snd)))
      (factorThruImageSubobject (I.arrow ≫ biprod.snd))
      (kernel.condition _)).ShortExact :=
    ShortComplex.shortExact_mk_kernel_ι _
  have himageQC : (Subobject.underlying.obj
      (imageSubobject (I.arrow ≫ biprod.snd))).IsQuasicoherent :=
    imageSubobject_isQuasicoherent _
  have hkerQC : (kernel (factorThruImageSubobject (I.arrow ≫ biprod.snd))).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel _
  have hker : IsZero (Hgroup X.ringCatSheaf ⊤ 1
      (kernel (factorThruImageSubobject (I.arrow ≫ biprod.snd)))) :=
    isZero_hgroup_one_of_mono (kernel.ι (factorThruImageSubobject (I.arrow ≫ biprod.snd)) ≫
      I.arrow ≫ biprod.fst) hkerQC hM
  exact DCAG.SerreAffinenessCriterion.isZero_hgroup_of_shortExact X ⊤ hS 1 hker
    (hH₁ (imageSubobject (I.arrow ≫ biprod.snd)) himageQC)

/-- The free module on `n + 1` elements is quasi-coherent. -/
instance isQuasicoherent_free_fin (X : Scheme.{u}) (n : ℕ) :
    (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin (n + 1)))).IsQuasicoherent := by
  induction n with
  | zero =>
      exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        (freeFinOneIso X.ringCatSheaf).symm inferInstance
  | succ n ih =>
      exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        (freeFinSuccIso X.ringCatSheaf (n + 1)) inferInstance

/-- If `H¹` vanishes on the quasi-coherent ideals, then it vanishes on the quasi-coherent submodules
of the free module on `n + 1` elements. -/
theorem isZero_hgroup_one_subobject_free
    (hH₁ : ∀ J : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj J).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J))) :
    ∀ (n : ℕ) (I : Subobject (SheafOfModules.free (R := X.ringCatSheaf)
      (ULift.{u} (Fin (n + 1))))),
      (Subobject.underlying.obj I).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj I)) := by
  intro n
  induction n with
  | zero =>
      intro I hI
      exact isZero_hgroup_one_of_mono (I.arrow ≫ (freeFinOneIso X.ringCatSheaf).hom) hI hH₁
  | succ n ih =>
      intro I hI
      exact isZero_hgroup_one_of_mono (I.arrow ≫ (freeFinSuccIso X.ringCatSheaf (n + 1)).inv) hI
        (isZero_hgroup_one_subobject_biprod hH₁
          (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin (n + 1)))) ih)

/-! ### Functions that cover the scheme -/

/-- A global function `r` is invertible on each open contained in `X_r`. -/
private theorem exists_mul_restrict_eq_one (r : Γ(X, ⊤)) {W : X.Opens} (hW : W ≤ X.basicOpen r) :
    ∃ w : ToType (X.ringCatSheaf.obj.obj (op W)),
      w * X.ringCatSheaf.obj.map (homOfLE (le_top : W ≤ ⊤)).op r = 1 := by
  have h : IsUnit (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op r) := by
    rw [show homOfLE (le_top : W ≤ ⊤) = homOfLE hW ≫ homOfLE (X.basicOpen_le r) from
      Subsingleton.elim _ _, op_comp, X.presheaf.map_comp, CommRingCat.comp_apply]
    exact RingHom.isUnit_map (X.presheaf.map (homOfLE hW).op).hom
      (X.toRingedSpace.isUnit_res_basicOpen r)
  exact ⟨(↑h.unit⁻¹ : Γ(X, W)), Units.inv_mul_of_eq h.unit_spec⟩

/-- On sections, the homomorphism `𝒪_Xᴵ ⟶ 𝒪_X` given by functions `f_i` takes `(c_i)` to
`∑ c_i f_i`. -/
private theorem freeHomEquiv_symm_sectionOfTop_app_freeMk {I : Type u} [Fintype I]
    (f : I → Γ(X, ⊤)) (W : X.Opens) (c : I → ToType (X.ringCatSheaf.obj.obj (op W))) :
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
      ((SheafOfModules.freeHomEquiv (SheafOfModules.unit X.ringCatSheaf)).symm
        (fun i ↦ DCAG.PresheafOfModules.sectionOfTop
          (SheafOfModules.unit X.ringCatSheaf).val (f i))).val).app (op W)
            (DCAG.SheafOfModules.freeMk (op W) c) =
      ∑ i, c i • (DCAG.PresheafOfModules.sectionOfTop
        (SheafOfModules.unit X.ringCatSheaf).val (f i)).eval (op W) := by
  refine (DCAG.SheafOfModules.app_freeMk
    ((SheafOfModules.freeHomEquiv (SheafOfModules.unit X.ringCatSheaf)).symm
      (fun i ↦ DCAG.PresheafOfModules.sectionOfTop
        (SheafOfModules.unit X.ringCatSheaf).val (f i))) (op W) c).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [DCAG.SheafOfModules.ιFree_comp_freeHomEquiv_symm,
    DCAG.SheafOfModules.unitHomEquiv_symm_app_unitOne]

/-- Let the opens `X_{f_i}` of finitely many functions `f_i` cover `X`.  Then `𝒪_Xᴵ ⟶ 𝒪_X` given by
the `f_i` is an epimorphism. -/
theorem epi_freeHomEquiv_symm_sectionOfTop {I : Type u} [Finite I] (f : I → Γ(X, ⊤))
    (hcover : ∀ x : X, ∃ i, x ∈ X.basicOpen (f i)) :
    Epi ((SheafOfModules.freeHomEquiv (SheafOfModules.unit X.ringCatSheaf)).symm
      (fun i ↦ DCAG.PresheafOfModules.sectionOfTop
        (SheafOfModules.unit X.ringCatSheaf).val (f i))) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {V} t ↦ ?_⟩
  rw [Opens.mem_grothendieckTopology]
  intro x hxV
  obtain ⟨i, hxi⟩ := hcover x
  refine ⟨V ⊓ X.basicOpen (f i), homOfLE inf_le_left, ?_, hxV, hxi⟩
  have hle : V ⊓ X.basicOpen (f i) ≤ X.basicOpen (f i) := inf_le_right
  obtain ⟨w, hw⟩ := exists_mul_restrict_eq_one (f i) hle
  have hkey : ∀ s : ToType (X.ringCatSheaf.obj.obj (op (V ⊓ X.basicOpen (f i)))),
      (s * w) * X.ringCatSheaf.obj.map
        (homOfLE (show V ⊓ X.basicOpen (f i) ≤ ⊤ from le_top)).op (f i) = s := by
    intro s
    rw [mul_assoc, hw, mul_one]
  set c : I → ToType (X.ringCatSheaf.obj.obj (op (V ⊓ X.basicOpen (f i)))) :=
    fun j ↦ if j = i then
      X.ringCatSheaf.obj.map (homOfLE (show V ⊓ X.basicOpen (f i) ≤ V from inf_le_left)).op
        (t : ToType (X.ringCatSheaf.obj.obj (op V))) * w
      else 0 with hc
  have hci : c i = X.ringCatSheaf.obj.map
      (homOfLE (show V ⊓ X.basicOpen (f i) ≤ V from inf_le_left)).op
      (t : ToType (X.ringCatSheaf.obj.obj (op V))) * w := by simp [hc]
  have hcj : ∀ j, j ≠ i → c j = 0 := fun j hj ↦ by simp [hc, hj]
  refine ⟨DCAG.SheafOfModules.freeMk (op (V ⊓ X.basicOpen (f i))) c, ?_⟩
  rw [freeHomEquiv_symm_sectionOfTop_app_freeMk f (V ⊓ X.basicOpen (f i)) c,
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [hcj j hj, zero_smul]) (by simp), hci]
  exact (smul_sectionOfTop_eval X.ringCatSheaf (f i) _ _).trans (hkey _)

/-! ### The unit ideal -/

/-- Let `H¹` vanish on the quasi-coherent ideals.  Then it vanishes on the kernel of every
homomorphism `𝒪_Xᴵ ⟶ 𝒪_X`, for a finite nonempty set `I`. -/
private theorem isZero_hgroup_one_kernel_free
    (hH₁ : ∀ J : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj J).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J)))
    {I : Type u} [Finite I] [Nonempty I]
    (q : SheafOfModules.free (R := X.ringCatSheaf) I ⟶ SheafOfModules.unit X.ringCatSheaf) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 1 (kernel q)) := by
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e : SheafOfModules.free (R := X.ringCatSheaf) I ≅
      SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin (n + 1))) :=
    (SheafOfModules.freeFunctor (R := X.ringCatSheaf)).mapIso
      (((Fintype.equivFin I).trans (finCongr hn)).trans Equiv.ulift.symm).toIso
  have : (SheafOfModules.free (R := X.ringCatSheaf) I).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm
      (isQuasicoherent_free_fin X n)
  exact isZero_hgroup_one_of_mono (kernel.ι q ≫ e.hom)
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel q)
    (isZero_hgroup_one_subobject_free hH₁ n)

/-- Let `H¹` vanish on the quasi-coherent ideals of `X`, and let the opens `X_{f_i}` of finitely
many functions cover `X`.  Then the `f_i` generate the unit ideal. -/
theorem span_eq_top_of_forall_mem_basicOpen
    (hH₁ : ∀ J : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj J).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J)))
    {I : Type u} [Finite I] [Nonempty I] (f : I → Γ(X, ⊤))
    (hcover : ∀ x : X, ∃ i, x ∈ X.basicOpen (f i)) :
    Ideal.span (Set.range f) = ⊤ := by
  have : Fintype I := Fintype.ofFinite I
  set q := (SheafOfModules.freeHomEquiv (SheafOfModules.unit X.ringCatSheaf)).symm
    (fun i ↦ DCAG.PresheafOfModules.sectionOfTop
      (SheafOfModules.unit X.ringCatSheaf).val (f i)) with hq
  have : Epi q := epi_freeHomEquiv_symm_sectionOfTop f hcover
  have hS : (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact :=
    ShortComplex.shortExact_mk_kernel_ι q
  obtain ⟨t, ht⟩ := DCAG.SerreAffinenessCriterion.surjective_app_of_isZero_hgroup_one
    X ⊤ hS (isZero_hgroup_one_kernel_free hH₁ q) (1 : Γ(X, ⊤))
  obtain ⟨a, ha⟩ := DCAG.SheafOfModules.exists_eq_sum_smul_freeHomEquiv q (op ⊤) t
  refine (Ideal.eq_top_iff_one _).2 ?_
  let b : I → Γ(X, ⊤) := fun i ↦ a i
  have hterm : ∀ i,
      a i • ((SheafOfModules.unit X.ringCatSheaf).freeHomEquiv q i).eval (op ⊤) =
        b i * f i := by
    intro i
    have h1 : (SheafOfModules.unit X.ringCatSheaf).freeHomEquiv q i =
        DCAG.PresheafOfModules.sectionOfTop (SheafOfModules.unit X.ringCatSheaf).val (f i) := by
      rw [hq, Equiv.apply_symm_apply]
    have h2 : ((SheafOfModules.unit X.ringCatSheaf).freeHomEquiv q i).eval (op ⊤) = f i :=
      (congrArg (fun s ↦ PresheafOfModules.sections.eval s (op ⊤)) h1).trans
        (DCAG.PresheafOfModules.sectionOfTop_val_top _ _)
    exact congrArg (a i • ·) h2
  have hone : ∑ i, b i * f i = (1 : Γ(X, ⊤)) :=
    ((Finset.sum_congr rfl fun i _ ↦ (hterm i).symm).trans ha).trans ht
  rw [← hone]
  exact Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

end DCAG.SerreCriterion
