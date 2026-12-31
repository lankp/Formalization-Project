/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleReducedDimensionOne/Extension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; proofs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.PropertiesOfSchemes.AmpleReducedDimensionOne.Criterion
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.Gluing
public import SchemeTheory.Varieties.SectionExtension.NilpotentRestrict

/-!
# Ample invertible sheaves on reduced schemes of dimension one

Every Noetherian, reduced and separated scheme of dimension at most one has an ample invertible
sheaf.

## Main definitions

The elided prefix is `DCAG.AmpleReducedDimensionOne`.

* `otherComponents`: the union of the irreducible components other than a given one.

## Main results

* `exists_sections_of_closeds_sup_eq_top`: let closed subsets `A` and `B` cover a reduced
  quasi-compact scheme. A section of a power of an invertible sheaf on `B`, whose nonvanishing locus
  is affine and misses `A`, has a power that extends with the same nonvanishing locus.
* `exists_isAmple_of_isReduced_of_topologicalKrullDim_le_one`: the ample invertible sheaf.

## References

* [Stacks, Tag 09NX]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible
open RingedSpaceModuleAdjunction
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace DCAG.AmpleReducedDimensionOne

/-! ### Restriction of sections -/

/-- A morphism of sheaves of modules maps a section that vanishes on `W` to a section that vanishes
on `W`. -/
theorem unit_app_eq_zero_of_hom {Z W : Scheme.{u}} (g : W ⟶ Z) {A B : Z.Modules} (φ : A ⟶ B)
    (V : Z.Opens) (y : Γ(A, V))
    (h : ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app A).app V y = 0) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app B).app V
      (AlgebraicGeometry.Scheme.Modules.Hom.app φ V y) = 0 := by
  have hnat := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality φ
  have h1 : AlgebraicGeometry.Scheme.Modules.Hom.app
      (φ ≫ (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app B) V y
      = AlgebraicGeometry.Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app A ≫
          (Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).map φ) V y :=
    congrArg (fun ψ : A ⟶ _ ↦ AlgebraicGeometry.Scheme.Modules.Hom.app ψ V y) hnat
  refine h1.trans ?_
  rw [AlgebraicGeometry.Scheme.Modules.Hom.comp_app]
  change AlgebraicGeometry.Scheme.Modules.Hom.app
    ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).map φ) V
      (AlgebraicGeometry.Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app A) V y) = 0
  rw [h, map_zero]

section Pullback

variable {Y Z : Scheme.{u}} (i : Z ⟶ Y) (N : Y.Modules)
  [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property N]
  [DCAG.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
    (structureSheafRing Z.toRingedSpace).property ((Scheme.Modules.pullback i).obj N)]

/-- If a section `c` of `N ^ k` restricts to a section `σ` of `(i^* N) ^ k`, then the preimage of
the nonvanishing locus of `c` is the nonvanishing locus of `σ`. -/
theorem preimage_nonvanishingOpen_eq_of_unit_app_top_eq (k : ℕ)
    (σ : (tensorPowerModule' ((Scheme.Modules.pullback i).obj N) ((k : ℕ) : ℤ)).sections)
    (c : Γ(AlgebraicGeometry.Scheme.Modules.tensorPowerModules N ((k : ℕ) : ℤ), ⊤))
    (hc : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (AlgebraicGeometry.Scheme.Modules.tensorPowerModules N ((k : ℕ) : ℤ))).app ⊤ c
      = (_root_.SheafOfModules.sectionsMap
          (AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso i N k).inv σ).eval (op ⊤)) :
    i ⁻¹ᵁ nonvanishingOpen (X := Y.toRingedSpace)
        (AlgebraicGeometry.Scheme.Modules.tensorPowerModules N ((k : ℕ) : ℤ))
        (sectionsOfTop _ c)
      = nonvanishingOpen (X := Z.toRingedSpace)
          (tensorPowerModule' ((Scheme.Modules.pullback i).obj N) ((k : ℕ) : ℤ)) σ := by
  refine preimage_nonvanishingOpen_eq_of_iso i
    (AlgebraicGeometry.Scheme.Modules.tensorPowerModules N ((k : ℕ) : ℤ)) (sectionsOfTop _ c) _ σ
    (AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso i N k) ?_
  refine (congrArg _ ((congrArg _ (sectionsOfTop_eval_top _ c)).trans hc)).trans ?_
  exact congrArg (fun φ ↦ (ConcreteCategory.hom (φ.val.app (op ⊤))) (σ.eval (op ⊤)))
    (AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso i N k).inv_hom_id

end Pullback

/-- The nonvanishing locus of a section that vanishes on `Z` misses the image of `Z`. -/
theorem notMem_nonvanishingLocus_of_unit_app_top_eq_zero {Y Z : Scheme.{u}} (j : Z ⟶ Y)
    (N : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N]
    (c : Γ(N, ⊤))
    (hc : ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app ⊤ c = 0) (z : Z) :
    j z ∉ nonvanishingLocus (X := Y.toRingedSpace) N (sectionsOfTop N c) := by
  intro hmem
  have heq := preimage_nonvanishingOpen_eq_of_iso j N (sectionsOfTop N c)
    ((Scheme.Modules.pullback j).obj N) (sectionsOfTop _ 0) (Iso.refl _)
    (by
      refine Eq.trans ?_ (sectionsOfTop_eval_top _ 0).symm
      exact (congrArg _ (sectionsOfTop_eval_top N c)).trans hc)
  have hz : z ∈ (j ⁻¹ᵁ nonvanishingOpen (X := Y.toRingedSpace) N (sectionsOfTop N c) : Z.Opens) :=
    hmem
  rw [heq] at hz
  exact Set.eq_empty_iff_forall_notMem.mp (nonvanishingLocus_sectionsOfTop_zero _) z hz

/-! ### Extension from a closed subset -/

section Closeds

variable {X : Scheme.{u}} {A B : Closeds X}

/-- The scheme-theoretic intersection of the reduced subschemes `A` and `B` maps to `A`. -/
theorem subschemeι_inclusion_mem (z : (vanishingIdeal A ⊔ vanishingIdeal B).subscheme) :
    (vanishingIdeal B).subschemeι (Scheme.IdealSheafData.inclusion le_sup_right z) ∈ A := by
  have h := congrArg (fun φ : _ ⟶ X ↦ φ z) (Scheme.IdealSheafData.inclusion_subschemeι
    (le_sup_right : vanishingIdeal B ≤ vanishingIdeal A ⊔ vanishingIdeal B))
  have hz := (Scheme.IdealSheafData.range_subschemeι _).le ⟨z, h.symm⟩
  exact (DCAG.AffineClosedUnion.support_vanishingIdeal A).le
    (Scheme.IdealSheafData.support_antitone le_sup_left hz)

variable (M : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property M]

local notation "Mpow[" n "]" => AlgebraicGeometry.Scheme.Modules.tensorPowerModules M ((n : ℕ) : ℤ)

/-- A section of an invertible sheaf that vanishes on the reduced subscheme `A` has its nonvanishing
locus outside `A`. -/
theorem notMem_nonvanishingLocus_of_mem (N : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (c : Γ(N, ⊤))
    (hc : ((Scheme.Modules.pullbackPushforwardAdjunction
      (vanishingIdeal A).subschemeι).unit.app N).app ⊤ c = 0) {x : X} (hx : x ∈ A) :
    x ∉ nonvanishingLocus (X := X.toRingedSpace) N (sectionsOfTop N c) := by
  obtain ⟨z, rfl⟩ : x ∈ Set.range (vanishingIdeal A).subschemeι := by
    rwa [Scheme.IdealSheafData.range_subschemeι, DCAG.AffineClosedUnion.support_vanishingIdeal]
  exact notMem_nonvanishingLocus_of_unit_app_top_eq_zero _ N c hc z

/-- Let closed subsets `A` and `B` cover a reduced quasi-compact scheme, and let `M` be an
invertible sheaf. A section of a power of `M` on the reduced subscheme `B`, whose nonvanishing locus
is affine and misses `A`, has a power that extends to a section with the same affine nonvanishing
locus. -/
theorem exists_sections_of_closeds_sup_eq_top [IsReduced X] [CompactSpace X] (hAB : A ⊔ B = ⊤)
    [DCAG.SheafOfModules.IsInvertible
      (vanishingIdeal B).subscheme.toRingedSpace.presheaf
      (structureSheafRing (vanishingIdeal B).subscheme.toRingedSpace).property
      ((Scheme.Modules.pullback (vanishingIdeal B).subschemeι).obj M)] {m : ℕ}
    (s : (tensorPowerModule' ((Scheme.Modules.pullback (vanishingIdeal B).subschemeι).obj M)
      ((m : ℕ) : ℤ)).sections)
    (hs : IsAffineOpen (nonvanishingOpen (X := (vanishingIdeal B).subscheme.toRingedSpace) _ s))
    (hA : ∀ z, (vanishingIdeal B).subschemeι z ∈ A →
      z ∉ nonvanishingLocus (X := (vanishingIdeal B).subscheme.toRingedSpace) _ s) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ t : (Mpow[m * N]).sections,
      IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) (Mpow[m * N]) t) ∧
        (vanishingIdeal B).subschemeι ⁻¹ᵁ
            nonvanishingOpen (X := X.toRingedSpace) (Mpow[m * N]) t =
          nonvanishingOpen (X := (vanishingIdeal B).subscheme.toRingedSpace) _ s := by
  let i := (vanishingIdeal B).subschemeι
  have : CompactSpace (vanishingIdeal B).subscheme := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨N, hN, hvan⟩ := AlgebraicGeometry.Scheme.Modules.exists_unit_app_eval_sectionPow'_eq_zero
    ((Scheme.Modules.pullback i).obj M) (Scheme.IdealSheafData.inclusion
      (le_sup_right : vanishingIdeal B ≤ vanishingIdeal A ⊔ vanishingIdeal B)) s
    fun z ↦ hA _ (subschemeι_inclusion_mem z)
  obtain ⟨c, hc, -⟩ := DCAG.AffineClosedUnion.existsUnique_unit_app_eq_of_closeds_sup_eq_top
    (Mpow[m * N]) hAB ⊤ _ (unit_app_eq_zero_of_hom _
      (AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIso i M (m * N)).inv ⊤ _ (hvan ⊤))
  have hpre := (preimage_nonvanishingOpen_eq_of_unit_app_top_eq i M (m * N) _ c hc.2).trans
    (Opens.ext (V := nonvanishingOpen (X := (vanishingIdeal B).subscheme.toRingedSpace) _ s)
      (nonvanishingLocus_sectionPow' ((Scheme.Modules.pullback i).obj M) s N hN))
  refine ⟨N, hN, sectionsOfTop _ c, ?_, hpre⟩
  refine isAffineOpen_of_isAffineOpen_preimage_of_subset_range i _ (fun x hx ↦ ?_) (hpre ▸ hs)
  rw [Scheme.IdealSheafData.range_subschemeι, DCAG.AffineClosedUnion.support_vanishingIdeal]
  exact (hAB.ge (Set.mem_univ x)).resolve_left fun h ↦
    notMem_nonvanishingLocus_of_mem (Mpow[m * N]) c hc.1 h hx

end Closeds

/-! ### The ample sheaf -/

variable (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]

/-- The union of the irreducible components other than `C`. -/
def otherComponents (C : irreducibleComponents X) : Closeds X where
  carrier := ⋃ D : {D : irreducibleComponents X // D ≠ C}, D.1.1
  isClosed' :=
    have : Finite (irreducibleComponents X) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    isClosed_iUnion_of_finite fun D ↦ isClosed_of_mem_irreducibleComponents D.1.1 D.1.2

/-- An irreducible component and the union of the others cover the scheme. -/
theorem otherComponents_sup_componentCloseds (C : irreducibleComponents X) :
    otherComponents X C ⊔ componentCloseds X C = ⊤ := by
  refine Closeds.ext (Set.eq_univ_of_forall fun x ↦ ?_)
  have hx := irreducibleComponent_mem_irreducibleComponents x
  by_cases h : (⟨_, hx⟩ : irreducibleComponents X) = C
  · exact Or.inr (h ▸ mem_irreducibleComponent)
  · exact Or.inl (Set.mem_iUnion.2 ⟨⟨_, h⟩, mem_irreducibleComponent⟩)

/-- Let `M` be an invertible sheaf on a reduced Noetherian scheme whose restriction to the
irreducible component `C` is ample. Then every point of `C` that is on no other component has an
affine neighborhood that is the nonvanishing locus of a section of a positive power of `M`. -/
theorem exists_sections_of_notMem_componentOverlap (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M]
    [AlgebraicGeometry.IsReduced X] (C : irreducibleComponents X)
    [DCAG.SheafOfModules.IsInvertible (componentScheme X C).toRingedSpace.presheaf
      (structureSheafRing (componentScheme X C).toRingedSpace).property
      ((Scheme.Modules.pullback (componentι X C)).obj M)]
    (hample : AlgebraicGeometry.Scheme.Modules.IsAmple (componentScheme X C)
      ((Scheme.Modules.pullback (componentι X C)).obj M))
    {x : X} (hx : x ∉ componentOverlap X) (hxC : x ∈ (C : Set X)) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property M (n : ℤ)).sections,
        x ∈ nonvanishingOpen (X := X.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property M (n : ℤ)) s ∧
          IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property M (n : ℤ)) s) := by
  obtain ⟨y, rfl⟩ := (range_componentι X C).ge hxC
  let W : X.Opens := ⟨(otherComponents X C : Set X)ᶜ, (otherComponents X C).isClosed.isOpen_compl⟩
  have hyW : y ∈ componentι X C ⁻¹ᵁ W := fun h ↦ by
    obtain ⟨⟨D, hD⟩, hy⟩ := Set.mem_iUnion.1 h
    exact hD ((existsUnique_mem_of_notMem_componentOverlap X hx).unique hy hxC)
  obtain ⟨m, hm, s, hys, hle, haff⟩ :=
    exists_sections_mem_nonvanishingOpen_le_of_isAmple _ hample _ y hyW
  obtain ⟨N, hN, t, ht, hpre⟩ := exists_sections_of_closeds_sup_eq_top M
    (otherComponents_sup_componentCloseds X C) s haff fun z hz h ↦ hle h hz
  exact ⟨m * N, Nat.mul_pos hm hN, t, hpre.ge hys, ht⟩

/-- **[Stacks, Tag 09NX]** A Noetherian, reduced and separated scheme of dimension at most one has
an ample invertible sheaf. -/
@[stacks 09NX]
theorem exists_isAmple_of_isReduced_of_topologicalKrullDim_le_one (Y : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsReduced Y] [Y.IsSeparated]
    (hdim : topologicalKrullDim (Y : Type u) ≤ 1) :
    ∃ (M : Y.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M),
      AlgebraicGeometry.Scheme.Modules.IsAmple Y M := by
  obtain ⟨M, hM, t, ht, hT, hC⟩ :=
    exists_isAffineOpen_nonvanishingOpen_isAmple_components Y hdim
  have : DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property M := hM
  refine ⟨M, hM, isAmple_of_isAffineOpen_nonvanishingOpen_of_forall_notMem M t ht fun x hx ↦ ?_⟩
  have hx' : x ∉ componentOverlap Y := fun h ↦ hx (hT h)
  obtain ⟨C, hxC, -⟩ := existsUnique_mem_of_notMem_componentOverlap Y hx'
  obtain ⟨L, hL, e, hample⟩ := hC C
  have : DCAG.SheafOfModules.IsInvertible (componentScheme Y C).toRingedSpace.presheaf
      (structureSheafRing (componentScheme Y C).toRingedSpace).property
      ((Scheme.Modules.pullback (componentι Y C)).obj M) :=
    AlgebraicGeometry.SheafOfModules.isInvertible_pullback (componentι Y C) M
  exact exists_sections_of_notMem_componentOverlap Y M C
    (AlgebraicGeometry.Scheme.Modules.isAmple_of_iso
      (show L ≅ (Scheme.Modules.pullback (componentι Y C)).obj M from e.symm) hample) hx' hxC

end DCAG.AmpleReducedDimensionOne
