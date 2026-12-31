/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartAgreement
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor

/-!
# The morphism to the relative `Proj` given by a class of quadruples

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `d ≥ 1` and `X` its relative `Proj`. An
element `ξ` of `F_d(W)` gives a morphism from `W` to the open `U_d` of `X`: on the inverse image of
an affine open `U` of `S` it is the morphism given by the restriction of `ξ` as an element for
`𝒜|_U`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.existsUnique_hom_degreeOpen`: the existence and
  uniqueness of this morphism.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.hom_degreeOpen_pullback`: it is natural in `W`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (P : RelativeProjData A) {k : ℕ}

/-- For a morphism `W ⟶ S`, the inverse images of the affine opens of `S` cover `W`. -/
theorem exists_mem_preimage_affineOpen {W : Scheme.{u}} (g : W ⟶ S) (x : W) :
    ∃ a : {U : S.Opens // IsAffineOpen U}, x ∈ g ⁻¹ᵁ a.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g.base x)) isOpen_univ
  exact ⟨⟨U, hU⟩, hx⟩

/-- The restriction of an element of `F_d(W)` to the inverse image of an open `U` comes from an
element for `𝒜|_U`. -/
private theorem exists_chartClassInv_eq_pullback {W : Scheme.{u}}
    (ξ : Fd (situationAlgebra A) (k : ℤ) W) :
    ∃ η : ∀ U : S.Opens, Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) (ξ.1 ⁻¹ᵁ U).toScheme,
      ∀ U, Fd.chartClassInv A U (η U) = Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ := by
  classical
  choose η hη using fun U : S.Opens ↦
    Fd.exists_chartClassInv_eq A U (Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ) (ξ.1 ∣_ U)
      (by rw [Fd.pullback_fst]; exact morphismRestrict_ι _ U)
  exact ⟨η, hη⟩

/-- An element `ξ` of `F_d(W)` gives a unique morphism `W ⟶ X` whose restriction to the inverse
image of each affine open `U` is the morphism given by the element for `𝒜|_U` that corresponds to
the restriction of `ξ`. -/
theorem Fd.existsUnique_hom_of_chartHom (hk : 0 < k) (W : Scheme.{u})
    (ξ : Fd (situationAlgebra A) (k : ℤ) W) :
    ∃! φ : W ⟶ P.scheme, ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (η : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) (ξ.1 ⁻¹ᵁ U).toScheme),
      Fd.chartClassInv A U η = Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ →
      (ξ.1 ⁻¹ᵁ U).ι ≫ φ = Fd.chartHom A U P hU hk _ η := by
  classical
  obtain ⟨η, hη⟩ := exists_chartClassInv_eq_pullback A ξ
  have key : ∀ (U V : S.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (Y : W.Opens)
      (jU : Y.toScheme ⟶ (ξ.1 ⁻¹ᵁ U).toScheme) (jV : Y.toScheme ⟶ (ξ.1 ⁻¹ᵁ V).toScheme),
      jU ≫ (ξ.1 ⁻¹ᵁ U).ι = Y.ι → jV ≫ (ξ.1 ⁻¹ᵁ V).ι = Y.ι →
      jU ≫ Fd.chartHom A U P hU hk _ (η U) = jV ≫ Fd.chartHom A V P hV hk _ (η V) := by
    intro U V hU hV Y jU jV hjU hjV
    rw [← Fd.chartHom_pullback A U P hU hk jU, ← Fd.chartHom_pullback A V P hV hk jV]
    refine Fd.chartHom_eq_of_chartClassInv_eq A U P hU hV hk _ _ ?_
    rw [Fd.chartClassInv_pullback, Fd.chartClassInv_pullback, hη U, hη V,
      ← Fd.pullback_comp, ← Fd.pullback_comp, hjU, hjV]
  obtain ⟨φ, hφ, huniq⟩ := Scheme.existsUnique_hom_of_opens_cover
    (fun a : {U : S.Opens // IsAffineOpen U} ↦ ξ.1 ⁻¹ᵁ a.1)
    (fun x ↦ exists_mem_preimage_affineOpen ξ.1 x)
    (fun a ↦ Fd.chartHom A a.1 P a.2 hk _ (η a.1))
    (fun a b ↦ key a.1 b.1 a.2 b.2 _ _ _ (W.homOfLE_ι _) (W.homOfLE_ι _))
  refine ⟨φ, ?_, ?_⟩
  · intro U hU ηU hηU
    refine (hφ ⟨U, hU⟩).trans ?_
    refine Fd.chartHom_eq_of_chartClassInv_eq A U P hU hU hk _ _ ?_
    rw [hη U, hηU]
  · intro φ' hφ'
    exact huniq φ' fun a ↦ hφ' a.1 a.2 (η a.1) (hη a.1)

/-! ### The morphism to the open `U_d` -/

/-- The morphism to `X` given by an element of `F_d(T)` for `𝒜|_U` has its image in `U_d`. -/
theorem Fd.chartHom_range_le (U : S.Opens) (hU : IsAffineOpen U) (hk : 0 < k) (T : Scheme.{u})
    (η : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Set.range (Fd.chartHom A U P hU hk T η).base ⊆ (P.degreeOpen k : Set P.scheme) := by
  have h1 : Set.range (Fd.chartHom A U P hU hk T η).base
      ⊆ Set.range ((P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen k).ι).base := by
    change Set.range ((Fd.chartRelativeEquiv A U P hU hk T η
      ≫ (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen k).ι)).base ⊆ _
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  rw [Scheme.Opens.range_ι] at h1
  exact h1.trans fun _ hy ↦ hy.2

/-- An element `ξ` of `F_d(W)` gives a unique morphism `W ⟶ U_d` whose restriction to the inverse
image of each affine open `U` is the morphism given by the element for `𝒜|_U` that corresponds to
the restriction of `ξ`. -/
theorem Fd.existsUnique_hom_degreeOpen (hk : 0 < k) (W : Scheme.{u})
    (ξ : Fd (situationAlgebra A) (k : ℤ) W) :
    ∃! φ : W ⟶ (P.degreeOpen k).toScheme, ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (η : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) (ξ.1 ⁻¹ᵁ U).toScheme),
      Fd.chartClassInv A U η = Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ →
      (ξ.1 ⁻¹ᵁ U).ι ≫ φ ≫ (P.degreeOpen k).ι = Fd.chartHom A U P hU hk _ η := by
  classical
  obtain ⟨φ, hφ, huniq⟩ := Fd.existsUnique_hom_of_chartHom A P hk W ξ
  obtain ⟨η, hη⟩ := exists_chartClassInv_eq_pullback A ξ
  have hrange : Set.range φ.base ⊆ Set.range ((P.degreeOpen k).ι).base := by
    rw [Scheme.Opens.range_ι]
    rintro x ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := exists_mem_preimage_affineOpen ξ.1 y
    refine Fd.chartHom_range_le A P a.1 a.2 hk _ (η a.1)
      ⟨(⟨y, ha⟩ : (ξ.1 ⁻¹ᵁ a.1).toScheme), ?_⟩
    exact congrArg (fun f ↦ f.base ⟨y, ha⟩) (hφ a.1 a.2 (η a.1) (hη a.1)).symm
  refine ⟨IsOpenImmersion.lift (P.degreeOpen k).ι φ hrange, ?_, ?_⟩
  · intro U hU ηU hηU
    rw [IsOpenImmersion.lift_fac]
    exact hφ U hU ηU hηU
  · intro φ' hφ'
    have hfac : φ' ≫ (P.degreeOpen k).ι = φ :=
      huniq _ fun U hU ηU hηU ↦ (Category.assoc _ _ _).symm.trans (hφ' U hU ηU hηU)
    have : φ' ≫ (P.degreeOpen k).ι
        = IsOpenImmersion.lift (P.degreeOpen k).ι φ hrange ≫ (P.degreeOpen k).ι :=
      hfac.trans (IsOpenImmersion.lift_fac (P.degreeOpen k).ι φ hrange).symm
    exact (cancel_mono (P.degreeOpen k).ι).mp this

/-! ### Naturality -/

/-- The morphism `W' ⟶ U_d` given by the inverse image of `ξ` under `h : W' ⟶ W` is the composite of
`h` with the morphism `W ⟶ U_d` given by `ξ`. -/
theorem Fd.hom_degreeOpen_pullback (hk : 0 < k) {W W' : Scheme.{u}} (h : W' ⟶ W)
    (ξ : Fd (situationAlgebra A) (k : ℤ) W) (φ : W ⟶ (P.degreeOpen k).toScheme)
    (hφ : ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (η : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) (ξ.1 ⁻¹ᵁ U).toScheme),
      Fd.chartClassInv A U η = Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ →
      (ξ.1 ⁻¹ᵁ U).ι ≫ φ ≫ (P.degreeOpen k).ι = Fd.chartHom A U P hU hk _ η)
    (φ' : W' ⟶ (P.degreeOpen k).toScheme)
    (hφ' : ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (η : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ)
        ((Fd.pullback h ξ).1 ⁻¹ᵁ U).toScheme),
      Fd.chartClassInv A U η = Fd.pullback ((Fd.pullback h ξ).1 ⁻¹ᵁ U).ι (Fd.pullback h ξ) →
      ((Fd.pullback h ξ).1 ⁻¹ᵁ U).ι ≫ φ' ≫ (P.degreeOpen k).ι
        = Fd.chartHom A U P hU hk _ η) :
    φ' = h ≫ φ := by
  classical
  obtain ⟨ψ, -, huniq⟩ := Fd.existsUnique_hom_degreeOpen A P hk W' (Fd.pullback h ξ)
  obtain ⟨η, hη⟩ := exists_chartClassInv_eq_pullback A ξ
  refine (huniq φ' hφ').trans (huniq (h ≫ φ) ?_).symm
  intro U hU ηU hηU
  have hj : (h ∣_ (ξ.1 ⁻¹ᵁ U)) ≫ (ξ.1 ⁻¹ᵁ U).ι
      = ((Fd.pullback h ξ).1 ⁻¹ᵁ U).ι ≫ h := morphismRestrict_ι h (ξ.1 ⁻¹ᵁ U)
  have step : ((Fd.pullback h ξ).1 ⁻¹ᵁ U).ι ≫ (h ≫ φ) ≫ (P.degreeOpen k).ι
      = (h ∣_ (ξ.1 ⁻¹ᵁ U)) ≫ (ξ.1 ⁻¹ᵁ U).ι ≫ φ ≫ (P.degreeOpen k).ι :=
    (congrArg (fun z ↦ ((Fd.pullback h ξ).1 ⁻¹ᵁ U).ι ≫ z)
          (Category.assoc h φ (P.degreeOpen k).ι)).trans
      ((Category.assoc ((Fd.pullback h ξ).1 ⁻¹ᵁ U).ι h (φ ≫ (P.degreeOpen k).ι)).symm.trans
        ((congrArg (fun z ↦ z ≫ φ ≫ (P.degreeOpen k).ι) hj.symm).trans
          (Category.assoc _ _ _)))
  refine step.trans ?_
  rw [hφ U hU (η U) (hη U),
    ← Fd.chartHom_pullback A U P hU hk (h ∣_ (ξ.1 ⁻¹ᵁ U)) (η U)]
  refine Fd.chartHom_eq_of_chartClassInv_eq A U P hU hU hk _ _ ?_
  rw [Fd.chartClassInv_pullback, hη U, ← Fd.pullback_comp, hj]
  exact (Fd.pullback_comp h ((Fd.pullback h ξ).1 ⁻¹ᵁ U).ι ξ).trans hηU.symm

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
