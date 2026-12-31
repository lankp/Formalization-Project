/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Cech/StandardCoverVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.CommutativeAlgebra.CechAcyclicity
public import Preliminaries.SitesAndSheaves.CechComplex
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.Schemes.Zariski.StandardOpenCover

/-!
# Čech cohomology for standard coverings of an affine open

Let `F` be a quasi-coherent module on a scheme `X`, `U` an affine open and `g` a finite family of
sections over `U` that generates the unit ideal. The Čech cohomology of `F` for the covering of `U`
by the basic opens of the members of `g` vanishes in positive degrees.

## Main definitions

* `DCAG.Cohomology.Cech.interEquiv`: the sections over an intersection of members of the covering,
  as a localization of `Γ(F, U)`.
* `DCAG.Cohomology.Cech.toCechTerm`, `DCAG.Cohomology.Cech.ofCechTerm`: the comparison with the
  algebraic Čech complex of `g`, degree by degree.

## Main results

* `DCAG.Cohomology.Cech.exactAt_cechComplex`: the Čech complex is exact in positive degrees.
* `DCAG.Cohomology.Cech.isZero_cechCohomology_of_isStandardOpenCover`: Čech cohomology vanishes in
  positive degrees.

## References

* [Stacks Project, Tag 01HT](https://stacks.math.columbia.edu/tag/01HT)
* [Stacks Project, Tag 01X9](https://stacks.math.columbia.edu/tag/01X9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.CategoryTheory.CechComplex DCAG.RingTheory.CechAcyclicity

universe u

namespace DCAG.Cohomology.Cech

/-! ### Standard open coverings -/

/-- A finite family that gives a standard open covering of the prime spectrum generates the unit
ideal. -/
theorem span_range_eq_top_of_isStandardOpenCoverOfSpectrum {R : Type u} [CommRing R] {n : ℕ}
    {g : Fin n → R} (hg : PrimeSpectrum.IsStandardOpenCoverOfSpectrum g) :
    Ideal.span (Set.range g) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp (hg.trans PrimeSpectrum.basicOpen_one)

/-! ### Auxiliary lemmas on infima and on morphisms of abelian groups -/

/-- The infimum of a family indexed by `Fin (m + 1)` splits off its first member. -/
theorem iInf_fin_succ {L : Type*} [CompleteLattice L] {m : ℕ} (h : Fin (m + 1) → L) :
    ⨅ k, h k = h 0 ⊓ ⨅ k : Fin m, h k.succ :=
  le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun k ↦ iInf_le _ k.succ))
    (le_iInf fun k ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) k)

/-- A finite sum of morphisms of abelian groups, evaluated at an element. -/
theorem sum_hom_apply {P Q : AddCommGrpCat.{u}} {ι : Type*} (s : Finset ι) (φ : ι → (P ⟶ Q))
    (x : P) : (∑ i ∈ s, φ i) x = ∑ i ∈ s, φ i x :=
  map_sum (AddMonoidHom.mk' (fun ψ : P ⟶ Q ↦ ψ x)
    fun a b ↦ AddCommGrpCat.hom_add_apply a b x) φ s

/-- An integer multiple of a morphism of abelian groups, evaluated at an element. -/
theorem zsmul_hom_apply {P Q : AddCommGrpCat.{u}} (k : ℤ) (φ : P ⟶ Q) (x : P) :
    (k • φ) x = k • φ x := rfl

/-! ### The intersections of a standard covering by basic opens -/

variable {X : Scheme.{u}}

/-- The basic open of the product of the sections selected by a tuple is the intersection of the
basic opens of those sections. -/
theorem basicOpen_tupleProd {U : X.Opens} {n : ℕ} (g : Fin n → Γ(X, U)) :
    ∀ {m : ℕ} (x : Fin (m + 1) → Fin n),
      X.basicOpen (tupleProd g x) = ⨅ k, X.basicOpen (g (x k)) := by
  intro m
  induction m with
  | zero =>
    intro x
    rw [tupleProd, Fin.prod_univ_one, iInf_fin_succ, iInf_of_empty, inf_top_eq]
  | succ m ih =>
    intro x
    rw [tupleProd, Fin.prod_univ_succ, Scheme.basicOpen_mul, iInf_fin_succ]
    exact congrArg _ (ih fun k ↦ x k.succ)

/-- The intersection of the basic opens selected by a tuple `x` is the basic open of `1 * tupleProd
g x`. -/
theorem inter_eq_basicOpen {U : X.Opens} {n : ℕ} (g : Fin n → Γ(X, U)) {m : ℕ}
    (x : Fin (m + 1) → Fin n) :
    inter (fun i ↦ X.basicOpen (g i)) x = X.basicOpen (1 * tupleProd g x) := by
  rw [inter_eq_iInf, one_mul, basicOpen_tupleProd]

/-- The intersections of members of the covering are contained in `U`. -/
theorem inter_le {U : X.Opens} {n : ℕ} (g : Fin n → Γ(X, U)) {m : ℕ} (x : Fin (m + 1) → Fin n) :
    inter (fun i ↦ X.basicOpen (g i)) x ≤ U := by
  rw [inter_eq_basicOpen]
  exact X.basicOpen_le _

section Comparison

variable (F : X.Modules) {U : X.Opens}

/-- The `Γ(X, U)`-linear restriction of sections of an `𝒪_X`-module between two opens contained in
`U`. -/
noncomputable def restrictLE {W₁ W₂ : X.Opens} (h : W₁ ≤ W₂) (h₂ : W₂ ≤ U) :
    letI := moduleOfLE F (h.trans h₂)
    letI := moduleOfLE F h₂
    Γ(F, W₂) →ₗ[Γ(X, U)] Γ(F, W₁) :=
  letI := moduleOfLE F (h.trans h₂)
  letI := moduleOfLE F h₂
  { toFun := F.presheaf.map (homOfLE h).op
    map_add' := map_add _
    map_smul' := fun r z ↦ by
      refine (F.map_smul (homOfLE h) (X.presheaf.map (homOfLE h₂).op r) z).trans ?_
      congr 1
      rw [← Functor.map_comp_apply]
      rfl }

variable [F.IsQuasicoherent] (hU : IsAffineOpen U) {n : ℕ} (g : Fin n → Γ(X, U))

/-- The sections of a quasi-coherent module `F` over the intersection selected by a tuple `x`
are the localization of `Γ(F, U)` away from `1 * tupleProd g x`. -/
noncomputable def interEquiv {m : ℕ} (x : Fin (m + 1) → Fin n) :
    letI := moduleOfLE F (inter_le g x)
    AwayLoc Γ(F, U) (1 * tupleProd g x) ≃ₗ[Γ(X, U)]
      Γ(F, inter (fun i ↦ X.basicOpen (g i)) x) :=
  letI := moduleOfLE F (inter_le g x)
  letI := isLocalizedModule_restrictₗ F hU (1 * tupleProd g x) (inter_eq_basicOpen g x)
    (inter_le g x)
  IsLocalizedModule.iso _ (restrictₗ F (inter_le g x))

/-- The equivalence `interEquiv` sends `z / 1` to the restriction of `z`. -/
theorem interEquiv_mk_one {m : ℕ} (x : Fin (m + 1) → Fin n) (z : Γ(F, U)) :
    interEquiv F hU g x (LocalizedModule.mk z 1) = F.presheaf.map (homOfLE (inter_le g x)).op z :=
  let := moduleOfLE F (inter_le g x)
  let := isLocalizedModule_restrictₗ F hU (1 * tupleProd g x) (inter_eq_basicOpen g x)
    (inter_le g x)
  IsLocalizedModule.iso_mk_one _ (restrictₗ F (inter_le g x)) z

/-- The inverse of `interEquiv` sends the restriction of `z` to `z / 1`. -/
theorem interEquiv_symm_apply {m : ℕ} (x : Fin (m + 1) → Fin n) (z : Γ(F, U)) :
    letI := moduleOfLE F (inter_le g x)
    (interEquiv F hU g x).symm (F.presheaf.map (homOfLE (inter_le g x)).op z) =
      LocalizedModule.mk z 1 := by
  rw [← interEquiv_mk_one F hU, LinearEquiv.symm_apply_apply]

/-- Omitting the `j`-th index of a tuple enlarges the corresponding intersection. -/
theorem inter_le_inter {m : ℕ} (y : Fin (m + 2) → Fin n) (j : Fin (m + 2)) :
    inter (fun i ↦ X.basicOpen (g i)) y ≤
      inter (fun i ↦ X.basicOpen (g i)) (fun i ↦ y (j.succAbove i)) :=
  leOfHom (interMap (fun i ↦ X.basicOpen (g i)) y j.succAbove)

/-- Under `interEquiv`, the restriction along the `j`-th face of a tuple is the map `resAway`
between localizations of `Γ(F, U)`. -/
theorem resAway_eq_interEquiv {m : ℕ} (y : Fin (m + 2) → Fin n) (j : Fin (m + 2)) :
    letI := moduleOfLE F (inter_le g y)
    letI := moduleOfLE F (inter_le g fun i ↦ y (j.succAbove i))
    resAway Γ(F, U) (dvd_face g 1 y j) =
      (interEquiv F hU g y).symm.toLinearMap ∘ₗ
        (restrictLE F (inter_le_inter g y j) (inter_le g fun i ↦ y (j.succAbove i))) ∘ₗ
          (interEquiv F hU g fun i ↦ y (j.succAbove i)).toLinearMap := by
  let := moduleOfLE F (inter_le g y)
  let := moduleOfLE F (inter_le g fun i ↦ y (j.succAbove i))
  refine LocalizedModule.lift_unique _ _ (isUnit_powers_awayLoc (dvd_face g 1 y j)) _ ?_
  refine LinearMap.ext fun z ↦ ?_
  have h2 : (restrictLE F (inter_le_inter g y j) (inter_le g fun i ↦ y (j.succAbove i)))
      (F.presheaf.map (homOfLE (inter_le g fun i ↦ y (j.succAbove i))).op z) =
      F.presheaf.map (homOfLE (inter_le g y)).op z := by
    exact (ConcreteCategory.congr_hom (F.presheaf.map_comp
      (homOfLE (inter_le g fun i ↦ y (j.succAbove i))).op
      (homOfLE (inter_le_inter g y j)).op) z).symm
  change (interEquiv F hU g y).symm
      ((restrictLE F (inter_le_inter g y j) (inter_le g fun i ↦ y (j.succAbove i)))
        ((interEquiv F hU g fun i ↦ y (j.succAbove i)) (LocalizedModule.mk z 1))) = _
  rw [interEquiv_mk_one, h2]
  exact interEquiv_symm_apply F hU g y z

/-! ### The degreewise comparison of the two Čech complexes -/

/-- The map in degree `m` from the Čech complex of the covering to the algebraic Čech complex of
`g`: at a tuple `x`, the component at `x` followed by the inverse of `interEquiv`. -/
noncomputable def toCechTerm (m : ℕ) :
    ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).X m ⟶
      AddCommGrpCat.of (CechTerm Γ(F, U) g 1 m) :=
  AddCommGrpCat.ofHom (AddMonoidHom.pi fun x ↦
    letI := moduleOfLE F (inter_le g x)
    (interEquiv F hU g x).symm.toLinearMap.toAddMonoidHom.comp
      (ConcreteCategory.hom (π (fun i ↦ X.basicOpen (g i)) F.presheaf m x)))

/-- The component of `toCechTerm` at a tuple. -/
theorem toCechTerm_apply (m : ℕ)
    (z : ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).X m)
    (x : Fin (m + 1) → Fin n) :
    letI := moduleOfLE F (inter_le g x)
    toCechTerm F hU g m z x =
      (interEquiv F hU g x).symm (π (fun i ↦ X.basicOpen (g i)) F.presheaf m x z) := rfl

/-- The map in degree `m` from the algebraic Čech complex of `g` to the Čech complex of the
covering. -/
noncomputable def ofCechTerm (m : ℕ) :
    AddCommGrpCat.of (CechTerm Γ(F, U) g 1 m) ⟶
      ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).X m :=
  lift (fun i ↦ X.basicOpen (g i)) F.presheaf fun x ↦
    letI := moduleOfLE F (inter_le g x)
    AddCommGrpCat.ofHom ((interEquiv F hU g x).toLinearMap.toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun x ↦ AwayLoc Γ(F, U) (1 * tupleProd g x)) x))

/-- The component of `ofCechTerm` at a tuple. -/
theorem ofCechTerm_comp_π (m : ℕ) (x : Fin (m + 1) → Fin n) :
    letI := moduleOfLE F (inter_le g x)
    ofCechTerm F hU g m ≫ π (fun i ↦ X.basicOpen (g i)) F.presheaf m x =
      AddCommGrpCat.ofHom ((interEquiv F hU g x).toLinearMap.toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun x ↦ AwayLoc Γ(F, U) (1 * tupleProd g x)) x)) :=
  lift_comp_π _ _ _ x

/-- The component of `ofCechTerm`, on elements. -/
theorem π_ofCechTerm (m : ℕ) (s : CechTerm Γ(F, U) g 1 m) (x : Fin (m + 1) → Fin n) :
    letI := moduleOfLE F (inter_le g x)
    π (fun i ↦ X.basicOpen (g i)) F.presheaf m x (ofCechTerm F hU g m s) =
      interEquiv F hU g x (s x) := by
  exact ConcreteCategory.congr_hom (ofCechTerm_comp_π F hU g m x) s

/-- `toCechTerm` is a retraction of `ofCechTerm`. -/
theorem ofCechTerm_comp_toCechTerm (m : ℕ) :
    ofCechTerm F hU g m ≫ toCechTerm F hU g m = 𝟙 _ := by
  refine ConcreteCategory.hom_ext _ _ fun s ↦ funext fun x ↦ ?_
  let := moduleOfLE F (inter_le g x)
  rw [AddCommGrpCat.comp_apply, toCechTerm_apply, π_ofCechTerm]
  exact LinearEquiv.symm_apply_apply _ _

/-- `ofCechTerm` is a retraction of `toCechTerm`. -/
theorem toCechTerm_comp_ofCechTerm (m : ℕ) :
    toCechTerm F hU g m ≫ ofCechTerm F hU g m = 𝟙 _ := by
  refine hom_ext (fun i ↦ X.basicOpen (g i)) F.presheaf fun x ↦ ?_
  let := moduleOfLE F (inter_le g x)
  rw [Category.assoc, ofCechTerm_comp_π, Category.id_comp]
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rw [AddCommGrpCat.comp_apply]
  change (interEquiv F hU g x) (toCechTerm F hU g m z x) = _
  rw [toCechTerm_apply, LinearEquiv.apply_symm_apply]

/-- `ofCechTerm` followed by `toCechTerm`, on elements. -/
theorem ofCechTerm_toCechTerm (m : ℕ)
    (z : ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).X m) :
    ofCechTerm F hU g m (toCechTerm F hU g m z) = z := by
  exact ConcreteCategory.congr_hom (toCechTerm_comp_ofCechTerm F hU g m) z

/-- `toCechTerm` followed by `ofCechTerm`, on elements. -/
theorem toCechTerm_ofCechTerm (m : ℕ) (s : CechTerm Γ(F, U) g 1 m) :
    toCechTerm F hU g m (ofCechTerm F hU g m s) = s := by
  exact ConcreteCategory.congr_hom (ofCechTerm_comp_toCechTerm F hU g m) s

omit [F.IsQuasicoherent] hU in
/-- The component at a tuple `y` of the Čech differential of a cochain is the alternating sum of the
restrictions along the faces of `y`. -/
theorem π_d_apply (m : ℕ)
    (z : ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).X m)
    (y : Fin (m + 2) → Fin n) :
    π (fun i ↦ X.basicOpen (g i)) F.presheaf (m + 1) y
        (((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).d m (m + 1) z) =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        F.presheaf.map (interMap (fun i ↦ X.basicOpen (g i)) y j.succAbove).op
          (π (fun i ↦ X.basicOpen (g i)) F.presheaf m (y ∘ j.succAbove) z) := by
  have h := ConcreteCategory.congr_hom
    (d_comp_π (fun i ↦ X.basicOpen (g i)) F.presheaf m y) z
  rw [AddCommGrpCat.comp_apply, sum_hom_apply] at h
  simpa only [zsmul_hom_apply, AddCommGrpCat.comp_apply] using h

/-- The maps `toCechTerm` commute with the differentials. -/
theorem d_comp_toCechTerm (m : ℕ) :
    ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).d m (m + 1) ≫
        toCechTerm F hU g (m + 1) =
      toCechTerm F hU g m ≫
        AddCommGrpCat.ofHom (cechD Γ(F, U) g 1 m).toAddMonoidHom := by
  refine ConcreteCategory.hom_ext _ _ fun z ↦ funext fun y ↦ ?_
  let := moduleOfLE F (inter_le g y)
  have hsmul : ∀ (k : ℕ) (v : AwayLoc Γ(F, U) (1 * tupleProd g y)),
      ((-1 : ℤ) ^ k) • v = ((-1 : Γ(X, U)) ^ k) • v := fun k v ↦ by
    rw [← Int.cast_smul_eq_zsmul Γ(X, U) ((-1 : ℤ) ^ k) v]
    norm_num
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  change (interEquiv F hU g y).symm
      (π (fun i ↦ X.basicOpen (g i)) F.presheaf (m + 1) y _) =
    cechD Γ(F, U) g 1 m (toCechTerm F hU g m z) y
  rw [π_d_apply, map_sum, cechD_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, hsmul]
  refine congrArg (fun w ↦ ((-1 : Γ(X, U)) ^ (j : ℕ)) • w) ?_
  rw [LinearMap.congr_fun (resAway_eq_interEquiv F hU g y j)
    (toCechTerm F hU g m z fun i ↦ y (j.succAbove i))]
  change _ = (interEquiv F hU g y).symm _
  refine congrArg (interEquiv F hU g y).symm ?_
  change F.presheaf.map _ _ = F.presheaf.map _ ((interEquiv F hU g fun i ↦ y (j.succAbove i)) _)
  rw [toCechTerm_apply]
  exact congrArg (F.presheaf.map _) (LinearEquiv.apply_symm_apply _ _).symm

/-- The maps `toCechTerm` commute with the differentials, on elements. -/
theorem toCechTerm_d (m : ℕ)
    (z : ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).X m) :
    toCechTerm F hU g (m + 1)
        (((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).d m (m + 1) z) =
      cechD Γ(F, U) g 1 m (toCechTerm F hU g m z) := by
  exact ConcreteCategory.congr_hom (d_comp_toCechTerm F hU g m) z

include hU in
/-- If `g` generates the unit ideal of `Γ(X, U)`, the Čech complex of a quasi-coherent module for
the covering of `U` by the basic opens of the members of `g` is exact in positive degrees. -/
@[ega "III 1.2.4" "special case"]
theorem exactAt_cechComplex (hg : Ideal.span (Set.range g) = ⊤) (p : ℕ) :
    ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).ExactAt (p + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  intro s hs
  obtain ⟨s, rfl⟩ :
      ∃ t : ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).X (p + 1), t = s :=
    ⟨s, rfl⟩
  have hs' : ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).d (p + 1) (p + 2) s
      = 0 := hs
  have h0 : cechD Γ(F, U) g 1 (p + 1) (toCechTerm F hU g (p + 1) s) = 0 := by
    rw [← toCechTerm_d, hs', map_zero]
  obtain ⟨u, hu⟩ := cech_exact g hg 1 p (toCechTerm F hU g (p + 1) s) h0
  refine ⟨ofCechTerm F hU g p u, ?_⟩
  change ((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).d p (p + 1)
    (ofCechTerm F hU g p u) = s
  rw [← ofCechTerm_toCechTerm F hU g (p + 1)
    (((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj F.presheaf).d p (p + 1)
      (ofCechTerm F hU g p u)), toCechTerm_d, toCechTerm_ofCechTerm, hu,
    ofCechTerm_toCechTerm]

end Comparison

/-- **Stacks 01X9.** The Čech cohomology of a quasi-coherent module for a finite standard open
covering of an affine open vanishes in positive degrees. -/
@[stacks 01X9,
  stacks 023O "Čech cohomology vanishing"]
theorem isZero_cechCohomology_of_isStandardOpenCover
    (X : Scheme.{u}) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) {n : ℕ} (g : Fin n → Γ(X, U))
    (hg : PrimeSpectrum.IsStandardOpenCoverOfSpectrum g) (p : ℕ) (hp : 0 < p) :
    IsZero (((cechComplexFunctor fun i ↦ X.basicOpen (g i)).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj).homology p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact (exactAt_cechComplex F hU g
    (span_range_eq_top_of_isStandardOpenCoverOfSpectrum hg) q).isZero_homology

end DCAG.Cohomology.Cech

end
