/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexShift.lean and
HomComplexSourceShiftCommShift.lean, DerivedHomSourceCommShift.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality

/-!
# The internal Hom complex and the shift

Let `(C, O)` be a ringed site and let `K` and `M` be complexes of `O`-modules. There are
isomorphisms of complexes

`SheafHom(K, M)[a] ≅ SheafHom(K, M[a])`,  `SheafHom(K, M)[c] ≅ SheafHom(K[b], M)` for `b + c = 0`,

natural in `K` and `M`. The first has no sign. The second carries in degree `n` the sign
`(-1)^(b n + b (b - 1) / 2)` of `CochainComplex.HomComplex.Cochain.leftShift`.

## Main definitions

* `AlgebraicGeometry.RingedSite.sheafHomTargetShiftIso`: the shift of the target.
* `AlgebraicGeometry.RingedSite.sheafHomSourceShiftIso`: the shift of the source.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomSourceShiftIso_zero`,
  `AlgebraicGeometry.RingedSite.sheafHomSourceShiftIso_add`: the shift of the source by `0` and by a
  sum.

## References

* [Stacks Project, Tag 0FNN](https://stacks.math.columbia.edu/tag/0FNN)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
  DCAG.SheafOfModules.Tensor

universe m s u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  {K M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}

/-! ### Signs -/

/-- `b₁(b₁ - 1)/2 + b₂(b₂ - 1)/2 + b₁b₂ = (b₁ + b₂)(b₁ + b₂ - 1)/2`. -/
theorem sourceShiftSign_add (b₁ b₂ : ℤ) :
    b₁ * (b₁ - 1) / 2 + b₂ * (b₂ - 1) / 2 + b₁ * b₂ = (b₁ + b₂) * ((b₁ + b₂) - 1) / 2 := by
  obtain ⟨k₁, hk₁⟩ := Int.even_mul_pred_self b₁
  obtain ⟨k₂, hk₂⟩ := Int.even_mul_pred_self b₂
  have h : (b₁ + b₂) * ((b₁ + b₂) - 1) = (k₁ + k₂ + b₁ * b₂) + (k₁ + k₂ + b₁ * b₂) := by
    rw [show (b₁ + b₂) * ((b₁ + b₂) - 1) = b₁ * (b₁ - 1) + b₂ * (b₂ - 1) + 2 * (b₁ * b₂) by ring,
      hk₁, hk₂]
    ring
  rw [hk₁, hk₂, h]
  lia

/-- The signs of the shifts of the source by `b₁` and by `b₂` multiply to the sign of the shift by
`b₁ + b₂`. -/
theorem sourceShiftSign_negOnePow (n b₁ b₂ n₁ n₁₂ b₁₂ : ℤ)
    (h₁ : n + b₁ = n₁) (h₂ : n₁ + b₂ = n₁₂) (hb : b₁ + b₂ = b₁₂) :
    (b₁ * n₁ + b₁ * (b₁ - 1) / 2).negOnePow * (b₂ * n₁₂ + b₂ * (b₂ - 1) / 2).negOnePow =
      (b₁₂ * n₁₂ + b₁₂ * (b₁₂ - 1) / 2).negOnePow := by
  subst h₁ h₂ hb
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff, ← sourceShiftSign_add b₁ b₂]
  exact ⟨-(b₁ * b₂), by ring⟩

/-- The differential of a shifted complex, on sections. -/
private lemma shiftObj_d_val_app_apply (H : CochainComplex (SheafOfModules.{s} (ringSheaf X.O)) ℤ)
    (b i j : ℤ) (U : X.C) (x : ((H⟦b⟧).X i).val.obj (op U)) :
    (((H⟦b⟧).d i j).val.app (op U)) x =
      b.negOnePow • ((H.d (i + b) (j + b)).val.app (op U) x) :=
  units_zsmul_val_app_apply _ _ _ x

/-- The restriction to the site over `U` of a unit multiple of a morphism. -/
private lemma units_zsmul_over (U : X.C) {A B : SheafOfModules.{m} (ringSheaf X.O)} (ε : ℤˣ)
    (φ : A ⟶ B) : (ε • φ).over U = ε • φ.over U :=
  over_hom_ext X fun _ _ _ ↦
    (units_zsmul_val_app_apply φ ε _ _).trans (units_zsmul_val_app_apply (φ.over U) ε _ _).symm

/-- The isomorphism `K[b]|_U ≅ (K|_U)[b]`, whose components are identities. -/
private noncomputable abbrev restrictComplexShiftIso
    (K : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (U : X.C) (b : ℤ) :
    restrictComplex X (K⟦b⟧) U ≅ (restrictComplex X K U)⟦b⟧ :=
  (((SheafOfModules.overFunctor (ringSheaf X.O) U).mapHomologicalComplex
    (ComplexShape.up ℤ)).commShiftIso b).app K

/-! ### The shift of the source -/

section Source

/-- The cochain from `K[b]|_U` to `M|_U` of a cochain from `K|_U` to `M|_U`. -/
noncomputable def cochainSourceShift (U : X.C) (b n n' : ℤ) (hn' : n + b = n')
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    Cochain (restrictComplex X (K⟦b⟧) U) (restrictComplex X M U) n' :=
  cochainReindex X U (σ := (· + b)) (τ := id) (fun _ _ _ ↦ by dsimp; lia)
    (fun p ↦ (b * n' + b * (b - 1) / 2).negOnePow • 𝟙 (K.X (p + b))) (fun q ↦ 𝟙 (M.X q)) c

/-- The components of `cochainSourceShift`. -/
lemma cochainSourceShift_v (U : X.C) (b n n' : ℤ) (hn' : n + b = n')
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) (p q : ℤ)
    (hpq : p + n' = q) :
    (cochainSourceShift X U b n n' hn' c).v p q hpq =
      (b * n' + b * (b - 1) / 2).negOnePow • c.v (p + b) q (by lia) := by
  refine (cochainReindex_v X U _ _ _ c p q hpq).trans ?_
  rw [units_zsmul_over, Linear.units_smul_comp]
  exact congrArg _ (over_hom_ext X fun _ _ _ ↦ rfl)

/-- `cochainSourceShift` is `CochainComplex.HomComplex.Cochain.leftShift`. -/
private lemma cochainSourceShift_eq_leftShift (U : X.C) (b n n' : ℤ) (hn' : n + b = n')
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    cochainSourceShift X U b n n' hn' c =
      (Cochain.ofHom (restrictComplexShiftIso X K U b).hom).comp
        (c.leftShift b n' hn') (zero_add n') := by
  ext p q hpq : 1
  rw [cochainSourceShift_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.leftShift_v _ b n' hn' p q hpq (p + b) (by lia)]
  simp

/-- `cochainSourceShift` commutes with the differentials up to the sign `(-1)^b`. -/
lemma cochainSourceShift_δ (U : X.C) (b n n' m m' : ℤ) (hn' : n + b = n') (hm' : m + b = m')
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    δ n' m' (cochainSourceShift X U b n n' hn' c) =
      b.negOnePow • cochainSourceShift X U b m m' hm' (δ n m c) := by
  rw [cochainSourceShift_eq_leftShift, cochainSourceShift_eq_leftShift, δ_ofHom_comp,
    Cochain.δ_leftShift _ b n' m' hn' m hm', Cochain.comp_units_smul]

/-- The morphism `SheafHom(K, M)^n ⟶ SheafHom(K[b], M)^{n'}` for `n + b = n'`. -/
noncomputable def sourceShiftHom (b n n' : ℤ) (hn' : n + b = n') :
    (sheafHomComplex X K M).obj.X n ⟶ (sheafHomComplex X (K⟦b⟧) M).obj.X n' :=
  homReindexMap X (σ := (· + b)) (τ := id) (fun _ _ _ ↦ by dsimp; lia)
    (fun p ↦ (b * n' + b * (b - 1) / 2).negOnePow • 𝟙 (K.X (p + b))) (fun q ↦ 𝟙 (M.X q))

/-- `sourceShiftHom` on sections. -/
@[simp]
lemma sectionsEquiv_sourceShiftHom (b n n' : ℤ) (hn' : n + b = n') (U : X.C)
    (s : ((sheafHomComplex X K M).obj.X n).val.obj (op U)) :
    (sheafHomComplex X (K⟦b⟧) M).sectionsEquiv U n'
        ((sourceShiftHom X b n n' hn').val.app (op U) s) =
      cochainSourceShift X U b n n' hn' ((sheafHomComplex X K M).sectionsEquiv U n s) :=
  sectionsEquiv_homReindexMap X _ _ _ U s

/-- The isomorphism `SheafHom(K, M)^n ≅ SheafHom(K[b], M)^{n'}` for `n + b = n'`. -/
@[simps hom]
noncomputable def sourceShiftIsoX (b n n' : ℤ) (hn' : n + b = n') :
    (sheafHomComplex X K M).obj.X n ≅ (sheafHomComplex X (K⟦b⟧) M).obj.X n' where
  hom := sourceShiftHom X b n n' hn'
  inv := homReindexMap X (σ := (· - b)) (τ := id) (fun _ _ _ ↦ by dsimp; lia)
    (fun p ↦ (b * n' + b * (b - 1) / 2).negOnePow •
      (K.XIsoOfEq (show p = p - b + b by lia)).hom) (fun q ↦ 𝟙 (M.X q))
  hom_inv_id := by
    refine (homReindexMap_comp X _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (homDegreeMap_id X n)
    refine homReindexMap_congr X _ _ (fun p ↦ by dsimp; lia) (fun q ↦ rfl) (fun p ↦ ?_) fun q ↦ ?_
    · simp [Linear.comp_units_smul, smul_smul]
    · simp
  inv_hom_id := by
    refine (homReindexMap_comp X _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (homDegreeMap_id X n')
    refine homReindexMap_congr X _ _ (fun p ↦ by dsimp; lia) (fun q ↦ rfl) (fun p ↦ ?_) fun q ↦ ?_
    · simp [Linear.comp_units_smul, smul_smul, CochainComplex.XIsoOfEq_shift]
    · simp

/-- The isomorphism `SheafHom(K, M)[c] ≅ SheafHom(K[b], M)` for `b + c = 0`. -/
noncomputable def sheafHomSourceShiftIso (b c : ℤ) (h : b + c = 0) :
    ((sheafHomComplex X K M).obj)⟦c⟧ ≅ (sheafHomComplex X (K⟦b⟧) M).obj :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ sourceShiftIsoX X b (n + c) n (by lia))
    fun i j _ ↦ SheafHomComplex.hom_ext _ fun U s ↦ by
      obtain rfl : c = -b := by lia
      rw [comp_val_app_apply, comp_val_app_apply, sourceShiftIsoX_hom, sourceShiftIsoX_hom,
        SheafHomComplex.sectionsEquiv_d, shiftObj_d_val_app_apply, map_zsmul_unit, map_zsmul_unit,
        sectionsEquiv_sourceShiftHom, sectionsEquiv_sourceShiftHom,
        cochainSourceShift_δ X U b (i + -b) i (j + -b) j (by lia) (by lia),
        Int.negOnePow_neg, SheafHomComplex.sectionsEquiv_d]

/-- The components of `sheafHomSourceShiftIso`. -/
@[simp]
lemma sheafHomSourceShiftIso_hom_f (b c : ℤ) (h : b + c = 0) (n : ℤ) :
    (sheafHomSourceShiftIso X (K := K) (M := M) b c h).hom.f n =
      sourceShiftHom X b (n + c) n (by lia) := rfl

/-- `sourceShiftHom` is natural in both complexes. -/
lemma sourceShiftHom_naturality (b n n' : ℤ) (hn' : n + b = n')
    {K' M' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : K' ⟶ K) (g : M ⟶ M') :
    sourceShiftHom X (K := K) (M := M) b n n' hn' ≫ homDegreeMap X (k⟦b⟧').f g.f n' =
      homDegreeMap X k.f g.f n ≫ sourceShiftHom X (K := K') (M := M') b n n' hn' := by
  refine (homReindexMap_comp X _ _ _ _ _ _).trans <|
    Eq.trans ?_ (homReindexMap_comp X _ _ _ _ _ _).symm
  refine homReindexMap_congr X _ _ (fun p ↦ rfl) (fun q ↦ rfl) (fun p ↦ ?_) fun q ↦ ?_
  · simp [Linear.units_smul_comp, Linear.comp_units_smul]
  · simp

/-- `sheafHomSourceShiftIso` is natural in both complexes. -/
lemma sheafHomSourceShiftIso_hom_naturality (b c : ℤ) (h : b + c = 0)
    {K' M' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : K' ⟶ K) (g : M ⟶ M') :
    (sheafHomSourceShiftIso X (K := K) (M := M) b c h).hom ≫ homMap X (k⟦b⟧') g =
      (homMap X k g)⟦c⟧' ≫ (sheafHomSourceShiftIso X (K := K') (M := M') b c h).hom :=
  HomologicalComplex.hom_ext _ _ fun n ↦ sourceShiftHom_naturality X b (n + c) n (by lia) k g

/-- The inverse of `sheafHomSourceShiftIso` is natural in both complexes. -/
lemma sheafHomSourceShiftIso_inv_naturality (b c : ℤ) (h : b + c = 0)
    {K' M' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : K' ⟶ K) (g : M ⟶ M') :
    homMap X (k⟦b⟧') g ≫ (sheafHomSourceShiftIso X (K := K') (M := M') b c h).inv =
      (sheafHomSourceShiftIso X (K := K) (M := M) b c h).inv ≫ (homMap X k g)⟦c⟧' := by
  rw [Iso.comp_inv_eq, Category.assoc, ← sheafHomSourceShiftIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- `sourceShiftHom` for `b = 0`. -/
lemma sourceShiftHom_zero (n n' : ℤ) (hn' : n + 0 = n') :
    sourceShiftHom X (K := K) (M := M) 0 n n' hn' ≫
        homDegreeMap X ((shiftFunctorZero _ ℤ).inv.app K).f (𝟙 M : M ⟶ M).f n' =
      ((sheafHomComplex X K M).obj.XIsoOfEq (show n = n' by lia)).hom := by
  obtain rfl : n' = n := by lia
  refine (homReindexMap_comp X _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ ((homDegreeMap_id X n').trans (by simp))
  refine homReindexMap_congr X _ _ (fun p ↦ by dsimp; lia) (fun q ↦ rfl) (fun p ↦ ?_) fun q ↦ ?_
  · simp [CochainComplex.shiftFunctorZero_inv_app_f]
  · simp

/-- `sourceShiftHom` for a sum `b₁ + b₂ = b₁₂`. -/
lemma sourceShiftHom_comp (b₁ b₂ b₁₂ n n₁ n₁₂ : ℤ) (hb : b₁ + b₂ = b₁₂)
    (h₁ : n + b₁ = n₁) (h₂ : n₁ + b₂ = n₁₂) :
    sourceShiftHom X (K := K) (M := M) b₁ n n₁ h₁ ≫
        sourceShiftHom X (K := K⟦b₁⟧) (M := M) b₂ n₁ n₁₂ h₂ ≫
        homDegreeMap X ((shiftFunctorAdd' _ b₁ b₂ b₁₂ hb).hom.app K).f (𝟙 M : M ⟶ M).f n₁₂ =
      sourceShiftHom X (K := K) (M := M) b₁₂ n n₁₂ (by lia) := by
  refine (congrArg (_ ≫ ·) (homReindexMap_comp X _ _ _ _ _ _)).trans <|
    (homReindexMap_comp X _ _ _ _ _ _).trans ?_
  refine homReindexMap_congr X _ _ (fun p ↦ by dsimp; lia) (fun q ↦ rfl) (fun p ↦ ?_) fun q ↦ ?_
  · rw [← sourceShiftSign_negOnePow n b₁ b₂ n₁ n₁₂ b₁₂ h₁ h₂ hb]
    simp [CochainComplex.shiftFunctorAdd'_hom_app_f', Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul]
  · simp

/-- The identification of equal degrees followed by `sourceShiftHom`. -/
private lemma XIsoOfEq_hom_comp_sourceShiftHom (b n n₁ n' : ℤ) (h : n = n₁) (hn' : n₁ + b = n') :
    ((sheafHomComplex X K M).obj.XIsoOfEq h).hom ≫ sourceShiftHom X b n₁ n' hn' =
      sourceShiftHom X (K := K) (M := M) b n n' (by lia) := by
  subst h
  simp

/-- `sheafHomSourceShiftIso` for `b = 0`. -/
lemma sheafHomSourceShiftIso_zero :
    (sheafHomSourceShiftIso X (K := K) (M := M) 0 0 (by lia)).hom ≫
        homMap X ((shiftFunctorZero _ ℤ).inv.app K) (𝟙 M) =
      (shiftFunctorZero _ ℤ).hom.app (sheafHomComplex X K M).obj := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  rw [HomologicalComplex.comp_f, sheafHomSourceShiftIso_hom_f, homMap_f, sourceShiftHom_zero,
    CochainComplex.shiftFunctorZero_hom_app_f]

/-- `sheafHomSourceShiftIso` for a sum `b₁ + b₂ = b₁₂`. -/
lemma sheafHomSourceShiftIso_add (b₁ b₂ b₁₂ c₁ c₂ c₁₂ : ℤ) (hb : b₁ + b₂ = b₁₂)
    (h₁ : b₁ + c₁ = 0) (h₂ : b₂ + c₂ = 0) (h₁₂ : b₁₂ + c₁₂ = 0) :
    (sheafHomSourceShiftIso X (K := K) (M := M) b₁₂ c₁₂ h₁₂).hom =
      (shiftFunctorAdd' _ c₁ c₂ c₁₂ (by lia)).hom.app (sheafHomComplex X K M).obj ≫
        (sheafHomSourceShiftIso X (K := K) (M := M) b₁ c₁ h₁).hom⟦c₂⟧' ≫
        (sheafHomSourceShiftIso X (K := K⟦b₁⟧) (M := M) b₂ c₂ h₂).hom ≫
        homMap X ((shiftFunctorAdd' _ b₁ b₂ b₁₂ hb).hom.app K) (𝟙 M) := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  simp only [HomologicalComplex.comp_f, CochainComplex.shiftFunctorAdd'_hom_app_f',
    CochainComplex.shiftFunctor_map_f', sheafHomSourceShiftIso_hom_f, homMap_f]
  rw [sourceShiftHom_comp X b₁ b₂ b₁₂ (p + c₂ + c₁) (p + c₂) p hb (by lia) (by lia)]
  exact (XIsoOfEq_hom_comp_sourceShiftHom X b₁₂ _ _ _ _ _).symm

end Source

/-! ### The shift of the target -/

section Target

/-- The cochain from `K|_U` to `M[a]|_U` of a cochain from `K|_U` to `M|_U`. -/
noncomputable def cochainTargetShift (U : X.C) (a n n' : ℤ) (hn' : n' + a = n)
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    Cochain (restrictComplex X K U) (restrictComplex X (M⟦a⟧) U) n' :=
  cochainReindex X U (σ := id) (τ := (· + a)) (fun _ _ _ ↦ by dsimp; lia)
    (fun p ↦ 𝟙 (K.X p)) (fun q ↦ 𝟙 (M.X (q + a))) c

/-- The components of `cochainTargetShift`. -/
lemma cochainTargetShift_v (U : X.C) (a n n' : ℤ) (hn' : n' + a = n)
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) (p q : ℤ)
    (hpq : p + n' = q) :
    (cochainTargetShift X U a n n' hn' c).v p q hpq = c.v p (q + a) (by lia) :=
  (cochainReindex_v X U _ _ _ c p q hpq).trans (over_hom_ext X fun _ _ _ ↦ rfl)

/-- `cochainTargetShift` is `CochainComplex.HomComplex.Cochain.rightShift`. -/
private lemma cochainTargetShift_eq_rightShift (U : X.C) (a n n' : ℤ) (hn' : n' + a = n)
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    cochainTargetShift X U a n n' hn' c =
      (c.rightShift a n' hn').comp
        (Cochain.ofHom (restrictComplexShiftIso X M U a).inv) (add_zero n') := by
  ext p q hpq : 1
  rw [cochainTargetShift_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    Cochain.rightShift_v _ a n' hn' p q hpq (q + a) (by lia)]
  simp

/-- `cochainTargetShift` commutes with the differentials up to the sign `(-1)^a`. -/
lemma cochainTargetShift_δ (U : X.C) (a n n' m m' : ℤ) (hn' : n' + a = n) (hm' : m' + a = m)
    (c : Cochain (restrictComplex X K U) (restrictComplex X M U) n) :
    δ n' m' (cochainTargetShift X U a n n' hn' c) =
      a.negOnePow • cochainTargetShift X U a m m' hm' (δ n m c) := by
  rw [cochainTargetShift_eq_rightShift, cochainTargetShift_eq_rightShift, δ_comp_ofHom,
    Cochain.δ_rightShift _ a n' m' hn' m hm', Cochain.units_smul_comp]

/-- The morphism `SheafHom(K, M)^n ⟶ SheafHom(K, M[a])^{n'}` for `n' + a = n`. -/
noncomputable def targetShiftHom (a n n' : ℤ) (hn' : n' + a = n) :
    (sheafHomComplex X K M).obj.X n ⟶ (sheafHomComplex X K (M⟦a⟧)).obj.X n' :=
  homReindexMap X (σ := id) (τ := (· + a)) (fun _ _ _ ↦ by dsimp; lia)
    (fun p ↦ 𝟙 (K.X p)) (fun q ↦ 𝟙 (M.X (q + a)))

/-- `targetShiftHom` on sections. -/
@[simp]
lemma sectionsEquiv_targetShiftHom (a n n' : ℤ) (hn' : n' + a = n) (U : X.C)
    (s : ((sheafHomComplex X K M).obj.X n).val.obj (op U)) :
    (sheafHomComplex X K (M⟦a⟧)).sectionsEquiv U n'
        ((targetShiftHom X a n n' hn').val.app (op U) s) =
      cochainTargetShift X U a n n' hn' ((sheafHomComplex X K M).sectionsEquiv U n s) :=
  sectionsEquiv_homReindexMap X _ _ _ U s

/-- The isomorphism `SheafHom(K, M)^n ≅ SheafHom(K, M[a])^{n'}` for `n' + a = n`. -/
@[simps hom]
noncomputable def targetShiftIsoX (a n n' : ℤ) (hn' : n' + a = n) :
    (sheafHomComplex X K M).obj.X n ≅ (sheafHomComplex X K (M⟦a⟧)).obj.X n' where
  hom := targetShiftHom X a n n' hn'
  inv := homReindexMap X (σ := id) (τ := (· - a)) (fun _ _ _ ↦ by dsimp; lia)
    (fun p ↦ 𝟙 (K.X p)) (fun q ↦ (M.XIsoOfEq (show q - a + a = q by lia)).hom)
  hom_inv_id := by
    refine (homReindexMap_comp X _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (homDegreeMap_id X n)
    refine homReindexMap_congr X _ _ (fun p ↦ rfl) (fun q ↦ by dsimp; lia) (fun p ↦ ?_) fun q ↦ ?_
    · simp
    · simp
  inv_hom_id := by
    refine (homReindexMap_comp X _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (homDegreeMap_id X n')
    refine homReindexMap_congr X _ _ (fun p ↦ rfl) (fun q ↦ by dsimp; lia) (fun p ↦ ?_) fun q ↦ ?_
    · simp
    · simp [CochainComplex.XIsoOfEq_shift]

/-- The isomorphism `SheafHom(K, M)[a] ≅ SheafHom(K, M[a])`. -/
noncomputable def sheafHomTargetShiftIso (a : ℤ) :
    ((sheafHomComplex X K M).obj)⟦a⟧ ≅ (sheafHomComplex X K (M⟦a⟧)).obj :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ targetShiftIsoX X a (n + a) n rfl)
    fun i j _ ↦ SheafHomComplex.hom_ext _ fun U s ↦ by
      rw [comp_val_app_apply, comp_val_app_apply, targetShiftIsoX_hom, targetShiftIsoX_hom,
        SheafHomComplex.sectionsEquiv_d, shiftObj_d_val_app_apply, map_zsmul_unit, map_zsmul_unit,
        sectionsEquiv_targetShiftHom, sectionsEquiv_targetShiftHom,
        cochainTargetShift_δ X U a (i + a) i (j + a) j rfl rfl, SheafHomComplex.sectionsEquiv_d]

/-- `sheafHomTargetShiftIso` on sections. -/
lemma sectionsEquiv_sheafHomTargetShiftIso_hom (a n : ℤ) (U : X.C)
    (s : ((((sheafHomComplex X K M).obj)⟦a⟧).X n).val.obj (op U)) :
    (sheafHomComplex X K (M⟦a⟧)).sectionsEquiv U n
        (((sheafHomTargetShiftIso X (K := K) (M := M) a).hom.f n).val.app (op U) s) =
      cochainTargetShift X U a (n + a) n rfl ((sheafHomComplex X K M).sectionsEquiv U (n + a) s) :=
  sectionsEquiv_targetShiftHom X a (n + a) n rfl U s

/-- `targetShiftHom` is natural in both complexes. -/
lemma targetShiftHom_naturality (a n n' : ℤ) (hn' : n' + a = n)
    {K' M' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : K' ⟶ K) (g : M ⟶ M') :
    targetShiftHom X (K := K) (M := M) a n n' hn' ≫ homDegreeMap X k.f (g⟦a⟧').f n' =
      homDegreeMap X k.f g.f n ≫ targetShiftHom X (K := K') (M := M') a n n' hn' := by
  refine (homReindexMap_comp X _ _ _ _ _ _).trans <|
    Eq.trans ?_ (homReindexMap_comp X _ _ _ _ _ _).symm
  refine homReindexMap_congr X _ _ (fun p ↦ rfl) (fun q ↦ rfl) (fun p ↦ ?_) fun q ↦ ?_
  · simp
  · simp

/-- `sheafHomTargetShiftIso` is natural in both complexes. -/
lemma sheafHomTargetShiftIso_hom_naturality (a : ℤ)
    {K' M' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : K' ⟶ K) (g : M ⟶ M') :
    (sheafHomTargetShiftIso X (K := K) (M := M) a).hom ≫ homMap X k (g⟦a⟧') =
      (homMap X k g)⟦a⟧' ≫ (sheafHomTargetShiftIso X (K := K') (M := M') a).hom :=
  HomologicalComplex.hom_ext _ _ fun n ↦ targetShiftHom_naturality X a (n + a) n rfl k g

end Target

end AlgebraicGeometry.RingedSite

end
