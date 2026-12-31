/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorBaseChangeSecondVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.AdmissibleQuasiIso
public import Preliminaries.DifferentialGradedAlgebra.Module.BaseChangeRegularBimodule
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorBaseChangeFirstVariable
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorComposition
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorQuasiIsoDevissage

/-!
# The composition of the derived tensor products with two bimodules

Let `A`, `B` and `C` be differential graded algebras such that
`(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ A ⊗_R B ⊗_R C` is an isomorphism in `D(C, d)`. Then the composition of
`- ⊗_A^𝐋 N` and `- ⊗_B^𝐋 N'`, for differential graded bimodules `N` and `N'`, is `- ⊗_A^𝐋 N''` for a
differential graded `(A, C)`-bimodule `N''`.

## Main results

* `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_of_second_propertyP`: if
  `M ⊗_B^𝐋 (B ⊗_R C) ⟶ M ⊗_B (B ⊗_R C)` is an isomorphism, then so is `M ⊗_B^𝐋 P' ⟶ M ⊗_B P'` for
  every bimodule `P'` with property (P).
* `DifferentialGraded.Bimodule.derivedTensorFunctorCompIsoOfBaseChange`: the statement above.

## References

* [Stacks Project, Tag 0BZ5](https://stacks.math.columbia.edu/tag/0BZ5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra DCAG.NatTransDevissage

variable {R : Type u} [CommRing R]

section BimoduleIso

variable {B C : DifferentialGradedAlgebra.{u, u} R}

/-- An isomorphism `N ≅ N'` of bimodules induces an isomorphism `- ⊗_B N ≅ - ⊗_B N'`. -/
def tensorModuleNatIso {N N' : Bimodule B C} (e : N ≅ N') :
    tensorCompFunctor N ≅ tensorCompFunctor N' where
  hom := tensorModuleNatTrans e.hom
  inv := tensorModuleNatTrans e.inv
  hom_inv_id := by rw [← tensorModuleNatTrans_comp, e.hom_inv_id, tensorModuleNatTrans_id]
  inv_hom_id := by rw [← tensorModuleNatTrans_comp, e.inv_hom_id, tensorModuleNatTrans_id]

/-- Let `N ≅ N'`. Then `W ⊗_B N ⟶ W' ⊗_B N` is a quasi-isomorphism if and only if
`W ⊗_B N' ⟶ W' ⊗_B N'` is. -/
theorem quasiIso_tensorCompFunctor_map_iff_of_iso {N N' : Bimodule B C} (e : N ≅ N')
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W') :
    QuasiIso ((forgetToCochainComplex C).map ((tensorCompFunctor N).map ρ)) ↔
      QuasiIso ((forgetToCochainComplex C).map ((tensorCompFunctor N').map ρ)) := by
  rw [← isIso_q_map_toHomotopyCategory_map_iff C ((tensorCompFunctor N).map ρ),
    ← isIso_q_map_toHomotopyCategory_map_iff C ((tensorCompFunctor N').map ρ)]
  exact NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (tensorModuleNatIso e)
      (toHomotopyCategory C ⋙ (quasiIsomorphisms C).Q)) ρ

end BimoduleIso

section Devissage

variable (B C : DifferentialGradedAlgebra.{u, u} R)

/-- The morphism `W ⊗_B Y ⟶ W' ⊗_B Y` in `D(C, d)`, natural in the `Bᵒᵖ ⊗_R C`-module `Y`. -/
def tensorBimoduleDerivedNatTrans {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W') :
    tensorBimoduleFunctor B C W ⋙ toHomotopyCategory C ⋙ (quasiIsomorphisms C).Q ⟶
      tensorBimoduleFunctor B C W' ⋙ toHomotopyCategory C ⋙ (quasiIsomorphisms C).Q :=
  Functor.whiskerRight (tensorBimoduleNatTrans B C ρ)
    (toHomotopyCategory C ⋙ (quasiIsomorphisms C).Q)

/-- The morphism `W ⊗_B Y ⟶ W' ⊗_B Y` is an isomorphism in `D(C, d)` if and only if it is a
quasi-isomorphism. -/
theorem isIso_tensorBimoduleDerivedNatTrans_app_iff
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W')
    (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) :
    IsIso ((tensorBimoduleDerivedNatTrans B C ρ).app Y) ↔
      QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app Y)) :=
  isIso_q_map_toHomotopyCategory_map_iff C ((tensorBimoduleNatTrans B C ρ).app Y)

/-- The functor `Y ↦ W ⊗_B Y` to `D(C, d)` preserves direct sums. -/
theorem preservesColimit_tensorBimoduleDerived (W : DifferentialGradedModule.{u, u, u} B)
    {ι : Type u} (Y : ι → DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) :
    PreservesColimit (Discrete.functor Y)
      (tensorBimoduleFunctor B C W ⋙ toHomotopyCategory C ⋙ (quasiIsomorphisms C).Q) := by
  have := preservesColimit_tensorBimoduleFunctor B C W Y
  have : PreservesColimit (Discrete.functor Y ⋙ tensorBimoduleFunctor B C W)
      (toHomotopyCategory C ⋙ (quasiIsomorphisms C).Q) := inferInstance
  infer_instance

/-- If `W ⊗_B Yᵢ ⟶ W' ⊗_B Yᵢ` is an isomorphism in `D(C, d)` for every `i`, then so is the morphism
for `⨁ᵢ Yᵢ`. -/
theorem isIso_tensorBimoduleDerivedNatTrans_app_directSumObj
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W')
    {ι : Type u} (Y : ι → DifferentialGradedModule.{u, u, u} (tensorAlgebra B C))
    (h : ∀ i, IsIso ((tensorBimoduleDerivedNatTrans B C ρ).app (Y i))) :
    IsIso ((tensorBimoduleDerivedNatTrans B C ρ).app (directSumObj Y)) := by
  classical
  have := preservesColimit_tensorBimoduleDerived B C W Y
  have := preservesColimit_tensorBimoduleDerived B C W' Y
  exact isIso_app_of_isColimit (tensorBimoduleDerivedNatTrans B C ρ) (Discrete.functor Y)
    (isColimitDirectSumObj Y) (fun j ↦ h j.as)

/-- If `W ⊗_B Y ⟶ W' ⊗_B Y` is a quasi-isomorphism, then so is `W ⊗_B Y[k] ⟶ W' ⊗_B Y[k]`. -/
theorem quasiIso_tensorBimoduleNatTrans_app_shift
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W')
    (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) (k : ℤ)
    (h : QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app Y))) :
    QuasiIso ((forgetToCochainComplex C).map
      ((tensorBimoduleNatTrans B C ρ).app (DifferentialGradedModule.shift Y k))) := by
  have h' := quasiIso_shiftFunctor_map C ((tensorBimoduleNatTrans B C ρ).app Y) k h
  rw [← quasiIso_iff_comp_left
    ((forgetToCochainComplex C).map (tensorBimoduleShiftIso B C W Y k).hom),
    ← Functor.map_comp, ← tensorBimoduleShiftIso_naturality B C ρ Y k, Functor.map_comp,
    quasiIso_iff_comp_right] at h'
  exact h'

/-- Let `X ⟶ Y ⟶ Z` be an admissible short exact sequence of `Bᵒᵖ ⊗_R C`-modules. If
`W ⊗_B - ⟶ W' ⊗_B -` is a quasi-isomorphism at `X` and at one of `Y` and `Z`, then also at the
other. -/
theorem quasiIso_tensorBimoduleNatTrans_app_of_isAdmissibleShortExact
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W')
    {X Y Z : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)} (i : X ⟶ Y) (p : Y ⟶ Z)
    (hip : DifferentialGradedModule.IsAdmissibleShortExact i p) :
    (QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app X)) →
        QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app Y)) →
        QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app Z))) ∧
      (QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app X)) →
        QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app Z)) →
        QuasiIso ((forgetToCochainComplex C).map ((tensorBimoduleNatTrans B C ρ).app Y))) :=
  quasiIso_natTrans_app_of_isAdmissibleShortExact C (tensorBimoduleNatTrans B C ρ) i p
    (isAdmissibleShortExact_tensorBimoduleFunctor_map B C W i p hip)
    (isAdmissibleShortExact_tensorBimoduleFunctor_map B C W' i p hip)

/-- If `W ⊗_B (B ⊗_R C) ⟶ W' ⊗_B (B ⊗_R C)` is an isomorphism in `D(C, d)`, then so is
`W ⊗_B Y ⟶ W' ⊗_B Y` for every `Bᵒᵖ ⊗_R C`-module `Y` with property (P). -/
theorem isIso_tensorBimoduleDerivedNatTrans_app_of_propertyP
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W')
    (hbase : IsIso ((tensorBimoduleDerivedNatTrans B C ρ).app
      (regularModule (tensorAlgebra B C))))
    {Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)} (F : PropertyPFiltration Y) :
    IsIso ((tensorBimoduleDerivedNatTrans B C ρ).app Y) := by
  classical
  have e := isIso_tensorBimoduleDerivedNatTrans_app_iff B C ρ
  refine PropertyPFiltration.induction
    (fun Z ↦ IsIso ((tensorBimoduleDerivedNatTrans B C ρ).app Z))
    (fun e h ↦ isIso_app_of_iso (tensorBimoduleDerivedNatTrans B C ρ) e h)
    (fun ι k ↦ ?_) (fun ι _ N hN ↦ ?_) (fun i p hip hK hM ↦ ?_) (fun i p hip hK hL ↦ ?_) F
  · exact isIso_tensorBimoduleDerivedNatTrans_app_directSumObj B C ρ
      (fun i ↦ DifferentialGradedModule.shift (regularModule (tensorAlgebra B C)) (k i))
      (fun i ↦ (e _).2 (quasiIso_tensorBimoduleNatTrans_app_shift B C ρ
        (regularModule (tensorAlgebra B C)) (k i) ((e _).1 hbase)))
  · exact isIso_tensorBimoduleDerivedNatTrans_app_directSumObj B C ρ N hN
  · exact (e _).2 ((quasiIso_tensorBimoduleNatTrans_app_of_isAdmissibleShortExact B C ρ i p hip).2
      ((e _).1 hK) ((e _).1 hM))
  · exact (e _).2 ((quasiIso_tensorBimoduleNatTrans_app_of_isAdmissibleShortExact B C ρ i p hip).1
      ((e _).1 hK) ((e _).1 hL))

/-- If `M ⊗_B^𝐋 (B ⊗_R C) ⟶ M ⊗_B (B ⊗_R C)` is an isomorphism, then so is `M ⊗_B^𝐋 P' ⟶ M ⊗_B P'`
for every bimodule `P'` with property (P). -/
theorem isIso_derivedTensorFunctorCounit_app_of_second_propertyP
    (M : DifferentialGradedModule.{u, u, u} B) (P' : Bimodule B C)
    (hbase : IsIso ((derivedTensorFunctorCounit (baseChangeBimodule B C)).app
      ((toHomotopyCategory B).obj M)))
    (hP' : Nonempty (PropertyPFiltration (toTensorModule B C P'))) :
    IsIso ((derivedTensorFunctorCounit P').app ((toHomotopyCategory B).obj M)) := by
  obtain ⟨W, ρ, hρ, hW⟩ := exists_quasiIso_leftOrthogonal_acyclic B M
  have hreg : IsIso ((tensorBimoduleDerivedNatTrans B C ρ).app
      (regularModule (tensorAlgebra B C))) :=
    (isIso_tensorBimoduleDerivedNatTrans_app_iff B C ρ _).2
      ((quasiIso_tensorCompFunctor_map_iff_of_iso (baseChangeRegularBimoduleIso B C).symm ρ).1
        ((isIso_derivedTensorFunctorCounit_app_iff_quasiIso (baseChangeBimodule B C) ρ hρ hW).1
          hbase))
  refine (isIso_derivedTensorFunctorCounit_app_iff_quasiIso P' ρ hρ hW).2 ?_
  refine (quasiIso_tensorCompFunctor_map_iff_of_iso
    (ofTensorModuleToTensorModuleIso B C P') ρ).1 ?_
  exact (isIso_tensorBimoduleDerivedNatTrans_app_iff B C ρ _).1
    (isIso_tensorBimoduleDerivedNatTrans_app_of_propertyP B C ρ hreg hP'.some)

end Devissage

section Assembly

variable (A B C : DifferentialGradedAlgebra.{u, u} R)

/-- If `(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ A ⊗_R B ⊗_R C` is an isomorphism in `D(C, d)`, then
`P ⊗_B^𝐋 P' ⟶ P ⊗_B P'` is an isomorphism for all bimodules `P` and `P'` with property (P). -/
theorem isIso_derivedTensorFunctorCounit_app_rightModule
    (h : IsIso (derivedTensorBaseChangeComparison A B C)) (P : Bimodule A B) (P' : Bimodule B C)
    (hP : Nonempty (PropertyPFiltration (toTensorModule A B P)))
    (hP' : Nonempty (PropertyPFiltration (toTensorModule B C P'))) :
    IsIso ((derivedTensorFunctorCounit P').app ((toHomotopyCategory B).obj P.rightModule)) :=
  isIso_derivedTensorFunctorCounit_app_rightModule_of_propertyP P'
    (isIso_derivedTensorFunctorCounit_app_of_second_propertyP B C (baseChangeModule A B) P'
      ((isIso_derivedTensorBaseChangeComparison_iff A B C).1 h) hP') P hP

/-- Let `Ñ ⟶ N` and `Ñ' ⟶ N'` be quasi-isomorphisms from bimodules with property (P).  If
`(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ A ⊗_R B ⊗_R C` is an isomorphism in `D(C, d)`, then the functors
`(- ⊗_A^𝐋 N) ⊗_B^𝐋 N'` and `- ⊗_A^𝐋 (Ñ ⊗_B Ñ')` from `D(A, d)` to `D(C, d)` are isomorphic. -/
@[stacks 0BZ5]
def derivedTensorFunctorCompIsoOfBaseChange
    (hiso : IsIso (derivedTensorBaseChangeComparison A B C))
    (N : Bimodule A B) (N' : Bimodule B C) :
    derivedTensorFunctor N ⋙ derivedTensorFunctor N' ≅
      derivedTensorFunctor (compTensorResolution N N') :=
  have := isIso_derivedTensorNatTrans (propertyPResolutionHom N) (quasiIso_propertyPResolutionHom N)
  have := isIso_derivedTensorNatTrans (propertyPResolutionHom N')
    (quasiIso_propertyPResolutionHom N')
  Functor.isoWhiskerRight (asIso (derivedTensorNatTrans (propertyPResolutionHom N))).symm
      (derivedTensorFunctor N') ≪≫
    Functor.isoWhiskerLeft (derivedTensorFunctor (propertyPResolution N))
      (asIso (derivedTensorNatTrans (propertyPResolutionHom N'))).symm ≪≫
    derivedTensorFunctorCompTensorIso (propertyPResolution N) (propertyPResolution N')
      (isIso_derivedTensorFunctorCounit_app_rightModule A B C hiso _ _
        (nonempty_propertyPFiltration_propertyPResolution N)
        (nonempty_propertyPFiltration_propertyPResolution N'))

end Assembly

end DifferentialGraded.Bimodule
