/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleSheafShiftedSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LeftGradedModuleShift
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjModuleSheafDegreeZeroMap

/-!
# The maps from the pieces of a graded module to the sheaves of its shifts

Let `π : X ⟶ S` be the relative `Proj` of a quasi-coherent graded algebra `𝒜` and `ℳ` a graded
`𝒜`-module with quasi-coherent pieces. The part of degree zero of the shift `ℳ(n)` is `ℳ_n`, hence
there is a map `π^*ℳ_n ⟶ ℳ(n)~`. On the chart over an affine open `W` it is the map
`Γ(W, ℳ)_n ⟶ Γ(Proj 𝒜(W), Γ(W, ℳ)(n)~)`, `m ↦ m / 1`.

## Main definitions

* `DCAG.RelativeProj.Situation.shiftedDegreeSheafMap`: the map `π^*ℳ_n ⟶ ℳ(n)~`.
* `DCAG.RelativeProj.Situation.sectionModuleShiftLinearMap`: the isomorphism of the graded modules
  of sections of `ℳ(n)` and `ℳ`, up to the degrees.

## Main results

* `DCAG.RelativeProj.Situation.homEquiv_shiftedDegreeSheafMap`: the adjoint map `ℳ_n ⟶ π_*ℳ(n)~`.
* `DCAG.RelativeProj.Situation.shiftedDegreeSheafMap_chart`: the map on the charts.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01MR](https://stacks.math.columbia.edu/tag/01MR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- The pieces of a shift of a graded module with quasi-coherent pieces are quasi-coherent. -/
instance isQuasicoherent_shift_piece (k n : ℤ) : ((ℳ.shift k).piece n).IsQuasicoherent :=
  inferInstanceAs ((ℳ.piece (n + k)).IsQuasicoherent)

/-- The isomorphism of `ℳ_n` with the piece of degree zero of `ℳ(n)`. -/
def shiftPieceZeroIso (n : ℤ) : ℳ.piece n ≅ (ℳ.shift n).piece 0 :=
  eqToIso (congrArg ℳ.piece (zero_add n).symm)

/-- The map `π^*ℳ_n ⟶ ℳ(n)~`. -/
def shiftedDegreeSheafMap (n : ℤ) :
    (Scheme.Modules.pullback (relativeProjToBase s)).obj (ℳ.piece n) ⟶
      moduleSheaf (ℳ.shift n) :=
  (Scheme.Modules.pullback (relativeProjToBase s)).map (shiftPieceZeroIso ℳ n).hom ≫
    degreeZeroSheafMap (ℳ.shift n)

/-- The map adjoint to `π^*ℳ_n ⟶ ℳ(n)~` is the isomorphism `ℳ_n ≅ ℳ(n)₀` followed by the map
`m ↦ m / 1`. -/
theorem homEquiv_shiftedDegreeSheafMap (n : ℤ) :
    (Scheme.Modules.pullbackPushforwardAdjunction (relativeProjToBase s)).homEquiv _ _
        (shiftedDegreeSheafMap ℳ n) =
      (shiftPieceZeroIso ℳ n).hom ≫ degreeZeroPushforwardHom (ℳ.shift n) :=
  (Adjunction.homEquiv_naturality_left _ _ _).trans
    (congrArg (_ ≫ ·) (homEquiv_degreeZeroSheafMap (ℳ.shift n)))

/-! ### The map on the charts -/

section Chart

open AlgebraicGeometry.ProjectiveSpectrum.Proj DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open DCAG.AlgebraicGeometry.ProjShiftedSections DCAG.GradedModule

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- The homomorphism `Γ(U, ℳ(n)) ⟶ Γ(U, ℳ)` that sends an element of degree `k` to the same element
in degree `k + n`. -/
def sectionModuleShiftAddHom (U : s.base.Opens) (n : ℤ) :
    sectionModule (ℳ.shift n) U →+ sectionModule ℳ U :=
  DirectSum.toAddMonoid fun k ↦ DirectSum.of (sectionModulePieces ℳ U) (k + n)

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- The homomorphism on an element of degree `k`. -/
theorem sectionModuleShiftAddHom_of (U : s.base.Opens) (n k : ℤ)
    (x : sectionModulePieces (ℳ.shift n) U k) :
    sectionModuleShiftAddHom ℳ U n (DirectSum.of (sectionModulePieces (ℳ.shift n) U) k x) =
      DirectSum.of (sectionModulePieces ℳ U) (k + n) x :=
  DirectSum.toAddMonoid_of _ k x

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- This homomorphism is linear over the graded ring of sections. -/
theorem sectionModuleShiftAddHom_smul (U : s.base.Opens) (n : ℤ) (w : s.sectionRing U)
    (z : sectionModule (ℳ.shift n) U) :
    sectionModuleShiftAddHom ℳ U n (w • z) = w • sectionModuleShiftAddHom ℳ U n z := by
  induction w using DirectSum.induction_on with
  | zero => rw [zero_smul, map_zero, zero_smul]
  | of i a =>
    induction z using DirectSum.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | of k x =>
      rw [sectionModule_of_smul_of (ℳ.shift n) U a x, sectionModuleShiftAddHom_of,
        sectionModuleShiftAddHom_of, sectionModule_of_smul_of ℳ U a x]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.ext (show (i : ℤ) + k + n = i + (k + n) by lia)
          (SheafOfModules.heq_castHom _ _ _ _))
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
  | add w w' hw hw' => rw [add_smul, map_add, hw, hw', add_smul]

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- The linear map `Γ(U, ℳ(n)) ⟶ Γ(U, ℳ)` that sends an element of degree `k` to the same element in
degree `k + n`. -/
def sectionModuleShiftLinearMap (U : s.base.Opens) (n : ℤ) :
    sectionModule (ℳ.shift n) U →ₗ[s.sectionRing U] sectionModule ℳ U where
  toFun := sectionModuleShiftAddHom ℳ U n
  map_add' := map_add _
  map_smul' := sectionModuleShiftAddHom_smul ℳ U n

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- This map sends elements of degree `k` to elements of degree `k` of the shift `Γ(U, ℳ)(n)`. -/
theorem sectionModuleShiftLinearMap_mem (U : s.base.Opens) (n : ℤ) (k : ℤ)
    (z : sectionModule (ℳ.shift n) U) (hz : z ∈ sectionModuleGrading (ℳ.shift n) U k) :
    sectionModuleShiftLinearMap ℳ U n z ∈ shiftedGrading (sectionModuleGrading ℳ U) n k := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨x, (sectionModuleShiftAddHom_of ℳ U n k x).symm⟩

/-- The morphism `Γ(W, ℳ(n))~ ⟶ Γ(W, ℳ)(n)~` of sheaves on the chart over `W`. -/
def moduleChartShiftComparison (W : s.base.affineOpens) (n : ℤ) :
    moduleChart (ℳ.shift n) W ⟶
      associatedModuleSheaf (s.sectionRingGrading W.1)
        (shiftedGrading (sectionModuleGrading ℳ W.1) n) :=
  DCAG.AlgebraicGeometry.ProjSheafFunctoriality.associatedModuleSheafMap
    (s.sectionRingGrading W.1) (sectionModuleGrading (ℳ.shift n) W.1)
    (shiftedGrading (sectionModuleGrading ℳ W.1) n) (sectionModuleShiftLinearMap ℳ W.1 n)
    (sectionModuleShiftLinearMap_mem ℳ W.1 n)

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- The isomorphism `ℳ_n ≅ ℳ(n)₀` does not change the sections. -/
private theorem heq_shiftPieceZeroIso (n : ℤ) (U : (Opens s.base)ᵒᵖ)
    (m : (ℳ.piece n).val.obj U) :
    HEq (((shiftPieceZeroIso ℳ n).hom.val.app U).hom m) m := by
  have key : ∀ (a : ℤ) (h : a = n), HEq
      (((eqToHom (congrArg ℳ.piece h.symm) : ℳ.piece n ⟶ ℳ.piece a).val.app U).hom m) m := by
    rintro a rfl
    rfl
  exact key (0 + n) (zero_add n)

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- The morphism `Γ(W, ℳ(n))~ ⟶ Γ(W, ℳ)(n)~` sends the global section `m / 1` given by a section `m`
of `ℳ_n` as an element of degree zero of `Γ(W, ℳ(n))` to the one given by `m` as an element of
degree `n` of `Γ(W, ℳ)`. -/
theorem moduleChartShiftComparison_degreeZeroToGlobalSections (W : s.base.affineOpens)
    (n : ℤ) (m : (ℳ.piece n).val.obj (op W.1)) :
    ((moduleChartShiftComparison ℳ W n).val.app (op ⊤)).hom
        (degreeZeroToGlobalSections (s.sectionRingGrading W.1)
          (sectionModuleGrading (ℳ.shift n) W.1)
          (degreeZeroSectionElem (ℳ.shift n) W.1
            (((shiftPieceZeroIso ℳ n).hom.val.app (op W.1)).hom m))) =
      degreeNToGlobalSections (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1) n
        ⟨DirectSum.of (sectionModulePieces ℳ W.1) n m, mem_sectionModuleGrading_of ℳ W.1 m⟩ := by
  refine Subtype.ext (funext fun x ↦ ?_)
  refine Eq.trans ?_ (degreeNToGlobalSections_apply (s.sectionRingGrading W.1)
    (sectionModuleGrading ℳ W.1) n
    ⟨DirectSum.of (sectionModulePieces ℳ W.1) n m, mem_sectionModuleGrading_of ℳ W.1 m⟩ x.1).symm
  refine (LocalizedModule.map_mk _ _ _ _).trans ?_
  refine congrArg (fun z ↦ LocalizedModule.mk z
    (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) ?_
  refine (sectionModuleShiftAddHom_of ℳ W.1 n 0 _).trans ?_
  exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (zero_add n)
    (heq_shiftPieceZeroIso ℳ n (op W.1) m))

/-- Let `m` be a section of `ℳ_n` over the affine open `W`. On the chart over `W`, the section of
`ℳ(n)~` given by `m` is the global section `m / 1` of `Γ(W, ℳ)(n)~`. -/
theorem shiftedDegreeSheafMap_chart (W : s.base.affineOpens) (n : ℤ)
    (m : (ℳ.piece n).val.obj (op W.1)) :
    ((moduleChartShiftComparison ℳ W n).val.app
        (op (relativeProjChart s W ⁻¹ᵁ (relativeProjToBase s ⁻¹ᵁ W.1)))).hom
      (((modulesDirectedGlueData (ℳ.shift n)).chartSectionsIso W
          (preimage_le_opensRange_relativeProjChart W)).hom.hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction (relativeProjToBase s)).homEquiv _ _
          (shiftedDegreeSheafMap ℳ n)).val.app (op W.1)).hom m)) =
      (associatedModuleSheaf (s.sectionRingGrading W.1)
          (shiftedGrading (sectionModuleGrading ℳ W.1) n)).val.map (homOfLE le_top).op
        (degreeNToGlobalSections (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1) n
          ⟨DirectSum.of (sectionModulePieces ℳ W.1) n m, mem_sectionModuleGrading_of ℳ W.1 m⟩) := by
  have h₁ : (((Scheme.Modules.pullbackPushforwardAdjunction (relativeProjToBase s)).homEquiv _ _
      (shiftedDegreeSheafMap ℳ n)).val.app (op W.1)).hom m =
      degreeZeroSection (ℳ.shift n) W (((shiftPieceZeroIso ℳ n).hom.val.app (op W.1)).hom m) :=
    (congrArg (fun k ↦ (k.val.app (op W.1)).hom m) (homEquiv_shiftedDegreeSheafMap ℳ n)).trans
      (degreeZeroPushforwardHom_app_apply (ℳ.shift n) W _)
  refine (congrArg (fun y ↦ ((moduleChartShiftComparison ℳ W n).val.app
      (op (relativeProjChart s W ⁻¹ᵁ (relativeProjToBase s ⁻¹ᵁ W.1)))).hom
    (((modulesDirectedGlueData (ℳ.shift n)).chartSectionsIso W
      (preimage_le_opensRange_relativeProjChart W)).hom.hom y)) h₁).trans ?_
  refine (congrArg (fun y ↦ ((moduleChartShiftComparison ℳ W n).val.app
      (op (relativeProjChart s W ⁻¹ᵁ (relativeProjToBase s ⁻¹ᵁ W.1)))).hom y)
    (chartSectionsIso_hom_degreeZeroSection (ℳ.shift n) W _)).trans ?_
  have hle : relativeProjChart s W ⁻¹ᵁ (relativeProjToBase s ⁻¹ᵁ W.1) ≤ ⊤ := le_top
  exact (PresheafOfModules.naturality_apply (moduleChartShiftComparison ℳ W n).val
    (homOfLE hle).op (degreeZeroToGlobalSections (s.sectionRingGrading W.1)
      (sectionModuleGrading (ℳ.shift n) W.1) (degreeZeroSectionElem (ℳ.shift n) W.1
        (((shiftPieceZeroIso ℳ n).hom.val.app (op W.1)).hom m)))).trans
    (congrArg (fun z ↦ (associatedModuleSheaf (s.sectionRingGrading W.1)
      (shiftedGrading (sectionModuleGrading ℳ W.1) n)).val.map (homOfLE hle).op z)
      (moduleChartShiftComparison_degreeZeroToGlobalSections ℳ W n m))

end Chart

end DCAG.RelativeProj.Situation

end
