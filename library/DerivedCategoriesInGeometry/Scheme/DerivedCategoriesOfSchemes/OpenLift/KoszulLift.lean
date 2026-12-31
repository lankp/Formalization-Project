/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/KoszulLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.KoszulCohomologyBijective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.KoszulDerivedSystemPerfect

/-!
# Morphisms from the structure sheaf of a quasi-compact open of an affine scheme

Let `X = Spec A`, `U = D(f₁) ∪ ⋯ ∪ D(f_r)` and `E` an object of `D(𝒪_X)` with quasi-coherent
cohomology. The truncated Koszul complexes of the powers of `f₁, …, f_r` form an inverse system of
perfect objects `I_e` with morphisms `I_e ⟶ 𝒪_X` that are isomorphisms on `U`.

## Main results

* `DCAG.DerivedQCoh.OpenLift.exists_koszulDerivedSystem_lift`: every morphism `𝒪_U ⟶ E|_U` is the
  restriction of a morphism `I_e ⟶ E` for some `e`, up to the isomorphism `I_e|_U ≅ 𝒪_U`.
* `DCAG.DerivedQCoh.OpenLift.exists_isPerfect_lift_of_structureSheaf`: the statement for a
  quasi-compact open `U`, with a perfect object in place of `I_e`.

## References

* [Stacks, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH)
* [Stacks, Tag 08DC](https://stacks.math.columbia.edu/tag/08DC)
* [Stacks, Tag 08DD](https://stacks.math.columbia.edu/tag/08DD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Koszul.DerivedSystem DCAG.Cohomology.OpenSubspace

namespace DCAG.DerivedQCoh.OpenLift

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Quasi-compact opens of an affine scheme -/

/-- A quasi-compact open of `Spec A` is the union of the basic opens of finitely many elements of
`A`. -/
theorem exists_unionOfBasicOpens_eq {A : CommRingCat.{u}} (U : (Spec A).Opens)
    (hU : IsCompact (U : Set (Spec A))) :
    ∃ (r : ℕ) (f : Fin r → A), unionOfBasicOpens f = U := by
  classical
  obtain ⟨s, hs, hEq⟩ :=
    (isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen
      (X := Spec A) (U := (U : Set (Spec A)))).mp ⟨hU, U.isOpen⟩
  let : Fintype s := hs.fintype
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let g : Fin (Fintype.card s) → Γ(Spec A, ⊤) := fun i ↦ (e i).val
  let f : Fin (Fintype.card s) → A := fun i ↦ (Scheme.ΓSpecIso A).hom (g i)
  have hU' : U = ⨆ i, (Spec A).basicOpen (g i) := by
    apply SetLike.coe_injective
    rw [hEq]
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Opens.mem_iSup]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨e.symm ⟨i, hi⟩, by simpa [g, e] using hx⟩,
      fun ⟨i, hx⟩ ↦ ⟨(e i).val, (e i).property, by simpa [g] using hx⟩⟩
  refine ⟨Fintype.card s, f, ?_⟩
  rw [hU']
  exact iSup_congr fun i ↦ (AlgebraicGeometry.basicOpen_eq_of_affine' (g i)).symm

/-! ### Lifting along the Koszul system -/

variable {A : CommRingCat.{u}} {r : ℕ}

/-- Let `U` be the union of the basic opens of `f₁, …, f_r` and let `E` have quasi-coherent
cohomology. For every morphism `α : 𝒪_U ⟶ E|_U` there are an index `e` and a morphism `γ : I_e ⟶ E`
whose restriction to `U` is that of `I_e ⟶ 𝒪_X` followed by `α`. -/
theorem exists_koszulDerivedSystem_lift (f : Fin r → A) (E : derivedCat A)
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := (Spec A).ringCatSheaf) E)
    (α : (restrictionToUnion f).obj (structureSheafObject A) ⟶ (restrictionToUnion f).obj E) :
    ∃ (e : ℕ) (γ : (koszulDerivedSystem f).obj (op e) ⟶ E),
      (restrictionToUnion f).map (canonicalKoszulToStructureSheaf f e) ≫ α =
        (restrictionToUnion f).map γ := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink (forget AddCommGrpCat.{u + 1})
  obtain ⟨x, hx⟩ := (bijective_cohomologyComparison f E hE).2 (sectionsEquivOfUnion f E α)
  replace hx : cohomologyComparisonHom f E x = α := (sectionsEquivOfUnion f E).injective hx
  obtain ⟨e, γ, hγ⟩ := Concrete.colimit_exists_rep (homGroupSystem f E) x
  refine ⟨e, γ, ?_⟩
  have h : (restrictionIsoOfUnion f e).hom ≫ (restrictionToUnion f).map γ = α := by
    rw [← cohomologyComparisonHom_colimit_ι f E e γ, hγ, hx]
  rw [← restrictionIsoOfUnion_inv, ← h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The statement of `exists_isPerfect_lift_of_structureSheaf` for the union of the basic opens of
`f₁, …, f_r`. -/
theorem exists_isPerfect_lift_of_structureSheaf_unionOfBasicOpens (f : Fin r → A)
    (E : derivedCat A) (hE : DCAG.DerivedQCoh.IsDQCoh (R := (Spec A).ringCatSheaf) E)
    (α : (restrictionToUnion f).obj (structureSheafObject A) ⟶ (restrictionToUnion f).obj E) :
    ∃ I : derivedCat A,
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec A).toRingedSpace) I ∧
      ∃ (β : I ⟶ structureSheafObject A) (γ : I ⟶ E),
        IsIso ((restrictionToUnion f).map β) ∧
        (restrictionToUnion f).map β ≫ α = (restrictionToUnion f).map γ := by
  obtain ⟨e, γ, hγ⟩ := exists_koszulDerivedSystem_lift f E hE α
  exact ⟨(koszulDerivedSystem f).obj (op e), isPerfect_koszulDerivedSystem_obj f e,
    canonicalKoszulToStructureSheaf f e, γ, isIso_restrictionToUnion_map_canonical f e, hγ⟩

/-- Let `U` be a quasi-compact open of `X = Spec A` and let `E` in `D(𝒪_X)` have quasi-coherent
cohomology. For every morphism `α : 𝒪_U ⟶ E|_U` there are a perfect object `I` and morphisms
`β : I ⟶ 𝒪_X` and `γ : I ⟶ E` such that `β|_U` is an isomorphism and `β|_U` followed by `α` is
`γ|_U`. -/
theorem exists_isPerfect_lift_of_structureSheaf {A : CommRingCat.{u}} (U : (Spec A).Opens)
    (hU : IsCompact (U : Set (Spec A))) (E : derivedCat A)
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := (Spec A).ringCatSheaf) E)
    (α : (derivedRestriction (Spec A).ringCatSheaf U).obj (structureSheafObject A) ⟶
      (derivedRestriction (Spec A).ringCatSheaf U).obj E) :
    ∃ I : derivedCat A,
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec A).toRingedSpace) I ∧
      ∃ (β : I ⟶ structureSheafObject A) (γ : I ⟶ E),
        IsIso ((derivedRestriction (Spec A).ringCatSheaf U).map β) ∧
        (derivedRestriction (Spec A).ringCatSheaf U).map β ≫ α =
          (derivedRestriction (Spec A).ringCatSheaf U).map γ := by
  obtain ⟨r, f, hf⟩ := exists_unionOfBasicOpens_eq U hU
  subst hf
  exact exists_isPerfect_lift_of_structureSheaf_unionOfBasicOpens f E hE α

end DCAG.DerivedQCoh.OpenLift
