/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/CohomologyOverAQuasiCompactOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Topology.Spectral.Prespectral
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasisDegreeOne
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
import Preliminaries.CohomologyOfSheaves.FilteredColimits.ModuleCohomologyDeltaFunctor
import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
import Preliminaries.MoreOnAlgebra.HomologyColimit
import Preliminaries.Topology.Bases.QuasiCompactOpens

/-!
# Cohomology over a quasi-compact open commutes with filtered colimits

Let `X` be a space with a basis of quasi-compact opens, in which the intersection of two
quasi-compact opens is quasi-compact, let `O` be a sheaf of rings on `X` and `U` a quasi-compact
open.

The proof is by induction on the degree. The start is the statement on sections, and the step needs
`Hⁿ(U, colim E) = 0` for `n > 0` and a filtered system `E` of injectives. This follows from the
vanishing of the Čech cohomology of finite covers by quasi-compact opens, whose terms are finite
products of sections over quasi-compact opens.

## Main definitions

* `DCAG.Cohomology.Vanishing.compactCovers`: the finite covers of quasi-compact opens by
  quasi-compact opens.

## Main results

* `DCAG.Cohomology.Vanishing.exists_compactCover_refines`: these covers are cofinal.
* `DCAG.Cohomology.Vanishing.isIso_colimit_post_Hfunctor_of_isCompact`: `Hᑫ(U, -)` commutes with
  filtered colimits.

## References

* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.Basis (OpenCover CechCohomologyIsZero compactOpens)

universe u

namespace DCAG.Cohomology.Vanishing

/-! ### Covers by quasi-compact opens -/

section Covers

variable {X : Type u} [TopologicalSpace X]

/-- A nonempty finite infimum of quasi-compact opens is quasi-compact. -/
theorem isCompact_coe_finsetInf [QuasiSeparatedSpace X] {κ : Type*} (f : κ → Opens X)
    (hf : ∀ k, IsCompact (f k : Set X)) {s : Finset κ} (hs : s.Nonempty) :
    IsCompact ((s.inf f : Opens X) : Set X) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s ha hs ih =>
    rw [Finset.inf_cons, Opens.coe_inf]
    exact QuasiSeparatedSpace.inter_isCompact _ _ (f a).isOpen (hf a) (s.inf f).isOpen ih

/-- The intersection of `m + 1` quasi-compact opens is quasi-compact. -/
theorem isCompact_coe_iInf [QuasiSeparatedSpace X] {m : ℕ} (f : Fin (m + 1) → Opens X)
    (hf : ∀ k, IsCompact (f k : Set X)) : IsCompact ((⨅ k, f k : Opens X) : Set X) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact isCompact_coe_finsetInf f hf Finset.univ_nonempty

/-- The finite covers of quasi-compact opens by quasi-compact opens. -/
def compactCovers (X : Type u) [TopologicalSpace X] : Set (OpenCover X) :=
  {W | Finite W.ι ∧ IsCompact (W.carrier : Set X) ∧ ∀ i, IsCompact (W.obj i : Set X)}

/-- The quasi-compact opens of a prespectral space form a basis. -/
theorem isBasis_compactOpens [PrespectralSpace X] : Opens.IsBasis (compactOpens X) :=
  PrespectralSpace.isBasis_opens X

/-- For a cover in `compactCovers`, the covered open, the members and their finite intersections are
quasi-compact. -/
theorem compactCovers_mem_compactOpens [QuasiSeparatedSpace X] (W : OpenCover X)
    (hW : W ∈ compactCovers X) :
    W.carrier ∈ compactOpens X ∧ (∀ i, W.obj i ∈ compactOpens X) ∧
      ∀ (p : ℕ) (s : Fin (p + 1) → W.ι), (⨅ k, W.obj (s k)) ∈ compactOpens X :=
  ⟨hW.2.1, hW.2.2, fun _ s ↦ isCompact_coe_iInf (fun k ↦ W.obj (s k)) fun _ ↦ hW.2.2 _⟩

/-- Every cover of a quasi-compact open is refined by a finite cover by quasi-compact opens. -/
theorem exists_compactCover_refines [PrespectralSpace X] [QuasiSeparatedSpace X] (U : Opens X)
    (hU : IsCompact (U : Set X)) (V : OpenCover X) (hV : V.carrier = U) :
    ∃ W ∈ compactCovers X, W.carrier = U ∧ W.Refines V := by
  obtain ⟨ι, J, W, hWo, hWc, hW, -, hWV⟩ :=
    hasCofinalCompactRefinements_of_isCompact_isOpen ‹_› ‹_› U.isOpen hU
      (fun i ↦ (V.obj i : Set X)) (fun i ↦ (V.obj i).isOpen) (by
        rw [← hV, ← V.iSup_eq, Opens.coe_iSup])
  refine ⟨⟨ULift.{u, 0} J, U, fun j ↦ ⟨W j.down, hWo _ j.down.2⟩, Opens.ext ?_⟩,
    ⟨Finite.of_equiv _ Equiv.ulift.symm, hU, fun j ↦ hWc _ j.down.2⟩, rfl, hV.symm,
    fun j ↦ hWV _ j.down.2⟩
  rw [Opens.coe_iSup, hW]
  ext x
  simp

end Covers

variable {X : Type u} [TopologicalSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {I : Type u} [SmallCategory I] [IsFiltered I]

/-! ### The Čech complex of a finite cover by quasi-compact opens -/

section Cech

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [PrespectralSpace X] [QuasiSeparatedSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The terms of the Čech complex are products of values of the presheaf. -/
private def cechComplexFunctorCompEvalIso {ι : Type u} (U : ι → Opens X) (n : ℕ) :
    cechComplexFunctor (A := AddCommGrpCat.{u}) U ⋙ HomologicalComplex.eval _ _ n ≅
      (Functor.whiskeringLeft (Discrete (Fin (n + 1) → ι)) (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj
        (Discrete.functor fun x ↦ op (inter U x)) ⋙ lim :=
  NatIso.ofComponents
    (fun P ↦ Pi.isoLimit (Discrete.functor (fun x : Fin (n + 1) → ι ↦ op (inter U x)) ⋙ P))
    fun {P Q} α ↦ limit.hom_ext fun x ↦ by
      let D := Discrete.functor fun x : Fin (n + 1) → ι ↦ op (inter U x)
      have h : Limits.Pi.map (fun x ↦ α.app (D.obj ⟨x⟩)) ≫ (Pi.isoLimit (D ⋙ Q)).hom ≫ limit.π _ x =
          (Pi.isoLimit (D ⋙ P)).hom ≫ limMap (Functor.whiskerLeft D α) ≫ limit.π _ x := by
        rw [limMap_π, Pi.isoLimit_hom_π, Pi.isoLimit_hom_π_assoc]
        exact Limits.Pi.map_π _ x.as
      exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

/-- The Čech complex of a finite cover by quasi-compact opens commutes with filtered colimits of
sheaves of modules. -/
private theorem preservesColimitsOfShape_cechComplexFunctor (W : OpenCover X)
    (hW : W ∈ compactCovers X) :
    PreservesColimitsOfShape I
      (SheafOfModules.toSheaf.{u} R ⋙
        sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
          cechComplexFunctor (A := AddCommGrpCat.{u}) W.obj) := by
  have := hW.1
  refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦ ?_
  have := (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim
    (Discrete (Fin (n + 1) → W.ι)) I AddCommGrpCat.{u}).2 inferInstance
  let G := (SheafOfModules.toSheaf.{u} R ⋙
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ⋙
      (Functor.whiskeringLeft (Discrete (Fin (n + 1) → W.ι)) (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj
        (Discrete.functor fun x ↦ op (inter W.obj x))
  have : PreservesColimitsOfShape I G := preservesColimitsOfShape_of_evaluation _ I fun x ↦
          Sections.preservesColimitsOfShape_secF_of_isCompact R (inter W.obj x.as) (by
            rw [inter_eq_iInf]
            exact isCompact_coe_iInf (fun k ↦ W.obj (x.as k)) fun k ↦ hW.2.2 _)
  have : PreservesColimitsOfShape I (G ⋙ lim) := comp_preservesColimitsOfShape G lim
  exact preservesColimitsOfShape_of_natIso (F := G ⋙ lim)
    (Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u} R ⋙
      sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (cechComplexFunctorCompEvalIso W.obj n)).symm

/-- The Čech cohomology in positive degrees of a filtered colimit of injectives vanishes for a
finite cover by quasi-compact opens. -/
theorem cechCohomologyIsZero_colimit (W : OpenCover X) (hW : W ∈ compactCovers X)
    (E : I ⥤ SheafOfModules.{u} R) (hE : ∀ i, Injective (E.obj i)) (n : ℕ) (hn : 0 < n) :
    CechCohomologyIsZero R (colimit E) W n := by
  have := preservesColimitsOfShape_cechComplexFunctor (I := I) R W hW
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := AddCommGrpCat.{u})
    (J := I) (ComplexShape.up ℕ) n
  let hc := isColimitOfPreserves ((SheafOfModules.toSheaf.{u} R ⋙
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      cechComplexFunctor (A := AddCommGrpCat.{u}) W.obj) ⋙
        HomologicalComplex.homologyFunctor _ _ n) (colimit.isColimit E)
  refine (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun i ↦ IsZero.eq_of_src ?_ _ _)
  have := hE i
  exact FlasqueCech.isZero_cechComplex_homology_of_isFlasque
    (BasisCycles.topSheaf R (E.obj i)) (⨆ k, W.obj k) W.obj rfl n hn

end Cech

/-! ### Cohomology -/

/-- For a quasi-compact open `U` and a filtered system `E` of injective modules,
`Hⁿ⁺¹(U, colim E) = 0`. -/
theorem isZero_Hfunctor_succ_obj_colimit_of_injective
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (U : Opens X) (hU : IsCompact (U : Set X))
    (E : I ⥤ SheafOfModules.{u} R) (hE : ∀ i, Injective (E.obj i)) (n : ℕ) :
    IsZero ((Hfunctor R U (n + 1)).obj (colimit E)) :=
  BasisCycles.isZero_hgroup_of_cech_isZero_on_basis R (colimit E) (compactOpens X)
    isBasis_compactOpens (compactCovers X) compactCovers_mem_compactOpens
    (fun V hV ↦ exists_compactCover_refines V hV)
    (fun W hW p hp ↦ cechCohomologyIsZero_colimit R W hW E hE p hp) U hU (n + 1) n.succ_pos

/-- For a quasi-compact open `U` and a filtered system `F` of modules, the map
`colim Hᑫ(U, Fᵢ) ⟶ Hᑫ(U, colim Fᵢ)` is an isomorphism. -/
@[stacks 01FF]
theorem isIso_colimit_post_Hfunctor_of_isCompact (F : I ⥤ SheafOfModules.{u} R) (U : Opens X)
    (hU : IsCompact (U : Set X)) (q : ℕ) : IsIso (colimit.post F (Hfunctor R U q)) := by
  have := Sections.preservesColimitsOfShape_secF_of_isCompact (I := I) R U hU
  exact DeltaFunctor.isIso_colimit_post_of_isIso_zero (ModuleDelta.cohomologyDeltaFunctor R U)
    (fun G ↦
      have : PreservesColimit G (secF R U : SheafOfModules.{u} R ⥤ AddCommGrpCat.{u}) :=
        PreservesColimitsOfShape.preservesColimit
      isIso_colimit_post_of_natIso G (secF R U).rightDerivedZeroIsoSelf)
    (fun M hM n ↦ have := hM; (secF R U).isZero_rightDerived_obj_injective_succ n M)
    (isZero_Hfunctor_succ_obj_colimit_of_injective R U hU) q F

end DCAG.Cohomology.Vanishing

end
