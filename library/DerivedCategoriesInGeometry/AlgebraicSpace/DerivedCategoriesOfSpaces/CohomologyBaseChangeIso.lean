/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFinitePresentation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTensorInstances
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineHomToStructureSheaf
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeAffineReduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeNoetherian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Limits.ModuleNoetherianModel
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerivedPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeCompFlat
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
import Preliminaries.Tags.StacksAttribute

/-!
# The base change isomorphism for `Rf_*(E ⊗^L 𝒢^•)`

For a cartesian square of algebraic spaces with `f` quasi-compact and quasi-separated,
`E ∈ D_QCoh(𝒪_X)` and a bounded above complex `𝒢^•` of quasi-coherent `𝒪_X`-modules flat over `Y`,
`Lg^*Rf_*(E ⊗^L 𝒢^•) ≅ Rf'_*(L(g')^*E ⊗^L (g')^*𝒢^•)` (Stacks 0A1K).

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_derivedTensor`: the base change map
  above is an isomorphism ([Stacks, Tag 0A1K]).
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`: the base change map
  `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is invertible for flat `f`, the case `𝒢^• = 𝒪_X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

/-- A property of objects that holds for zero objects and is invariant under isomorphisms holds for
the terms of the complex with `M` in one degree if it holds for `M`. -/
theorem HomologicalComplex.prop_single_obj_X {C ι : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] [DecidableEq ι] (c : ComplexShape ι) (P : ObjectProperty C)
    (hz : ∀ ⦃N : C⦄, IsZero N → P N) (hP : ∀ ⦃M N : C⦄, (M ≅ N) → P M → P N) {M : C} (hM : P M)
    (i j : ι) : P (((HomologicalComplex.single C c j).obj M).X i) := by
  rcases eq_or_ne i j with rfl | h
  · exact hP (HomologicalComplex.singleObjXSelf c i M).symm hM
  · exact hz (HomologicalComplex.isZero_single_obj_X c j M i h)

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

/-- Stacks 0A1K for `E ⊗^L 𝒢^•`, with the comparison built from
`smallEtaleDerivedPullbackQComparison`. -/
private theorem isIso_baseChangeComp_derivedTensor_pullbackQComparison
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : IsPullback g' f' f g) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : ∃ b : ℤ, ∀ i, b < i → IsZero (G.X i)) (hq : ∀ n, (G.X n).IsQuasicoherentOnSite)
    (hfl : ∀ n, IsFlatOver B S hS X.2 f.hom (G.X n)) :
    IsIso (smallEtaleDerivedBaseChangeComp B S hS f g f' g' sq.w
      (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))
      (((smallEtaleDerivedTensor B S hS X').obj
        ((smallEtaleDerivedModulePullback B S hS g').obj E)).obj
        (DerivedCategory.Q.obj
          (((DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
            (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS X)
            (smallEtaleRingedToposHom B S hS g').toModulesHom).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj G)))
      ((smallEtaleDerivedPullbackTensorIso g').hom.app (E, DerivedCategory.Q.obj G) ≫
        ((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS g').obj E)).map
          (smallEtaleDerivedPullbackQComparison g' G))) := by
  obtain ⟨b, hb⟩ := hGb
  have : G.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff G b).2 hb
  have := pullbackModules_smallEtale_additive (B := B) (S := S) (hS := hS) g'
  have hK := qcohDerived_Q_obj_of_isQuasicoherentOnSite G hq
  have hK' := qcohDerived_Q_obj_of_isQuasicoherentOnSite
    (((DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
      (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS X)
      (smallEtaleRingedToposHom B S hS g').toModulesHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj G)
    fun n ↦ isQuasicoherentOnSite_pullbackModules B S hS g' (G.X n) (hq n)
  have h2 := affineChartwiseBaseChange_tensor B S hS f g f' g' sq.w E _ hE hK _ hK' _
    (affineChartwiseBaseChange_pullbackQComparison B S hS sq G b hq hfl)
  exact isIso_smallEtaleDerivedBaseChangeComp_of_affineChartwiseBaseChange B S hS sq hfqc
    hfqs _ (qcohDerived_smallEtaleDerivedTensor X _ _ hE hK) _
    (qcohDerived_smallEtaleDerivedTensor X' _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g' _ hE) hK') _ h2

section Single

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- **Stacks 0A1K.** For a cartesian square of algebraic spaces with `f` quasi-compact and
quasi-separated, `E ∈ D_QCoh(𝒪_X)` and a bounded above complex `𝒢^•` of quasi-coherent
`𝒪_X`-modules flat over `Y`, the base change map
`Lg^*Rf_*(E ⊗^L 𝒢^•) ⟶ Rf'_*(L(g')^*E ⊗^L (g')^*𝒢^•)` is an isomorphism. -/
@[stacks 0A1K]
theorem isIso_smallEtaleDerivedBaseChangeComp_derivedTensor
    (sq : IsPullback g' f' f g) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : ∃ b : ℤ, ∀ i, b < i → IsZero (G.X i)) (hq : ∀ n, (G.X n).IsQuasicoherentOnSite)
    (hfl : ∀ n, IsFlatOver B S hS X.2 f.hom (G.X n)) :
    IsIso (smallEtaleDerivedBaseChangeComp B S hS f g f' g' sq.w
      (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))
      (((smallEtaleDerivedTensor B S hS X').obj
        ((smallEtaleDerivedModulePullback B S hS g').obj E)).obj
        (DerivedCategory.Q.obj (((modulePullback B S hS g').mapHomologicalComplex
          (ComplexShape.up ℤ)).obj G)))
      ((smallEtaleDerivedPullbackTensorIso g').hom.app (E, DerivedCategory.Q.obj G) ≫
        ((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS g').obj E)).map
          (smallEtaleDerivedModulePullbackQComparison g' G))) := by
  have hiso :=
    isIso_baseChangeComp_derivedTensor_pullbackQComparison sq hfqc hfqs E hE G hGb hq hfl
  unfold smallEtaleDerivedModulePullbackQComparison
  rw [Functor.map_comp, ← Category.assoc]
  exact isIso_smallEtaleDerivedBaseChangeComp_of_comp_inv B S hS f g f' g' sq.w _ _ _ hiso
    (@Functor.map_isIso _ _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _ (NatIso.hom_app_isIso _ _)))

/-- For a bounded above complex `𝒢^•` of flat `𝒪_X`-modules, the comparison
`Lg^*𝒢^• ⟶ g^*𝒢^•` is an isomorphism. -/
theorem isIso_smallEtaleDerivedModulePullbackQComparison_of_isFlat (g : X' ⟶ X)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) (n : ℤ)
    [G.IsStrictlyLE n]
    (hG : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (G.X i)) :
    IsIso (smallEtaleDerivedModulePullbackQComparison g G) := by
  have := isIso_smallEtaleDerivedModulePullbackComparison_app B S hS g
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj G)
    (smallEtaleModuleKFlat_of_isStrictlyLE B S hS X G n hG)
  have hc : IsIso (smallEtaleDerivedPullbackQComparison g G) := by
    rw [smallEtaleDerivedPullbackQComparison.eq_1]
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' inferInstance
      (Iso.isIso_hom ((DerivedCategory.quotientCompQhIso _).app _)))
  unfold smallEtaleDerivedModulePullbackQComparison
  exact @IsIso.comp_isIso' _ _ _ _ _ _ _ hc
    (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _ (NatIso.hom_app_isIso _ _))

/-- **The unit law** `E ⊗^L 𝒪_X ≅ E`, with `𝒪_X` as a complex in degree `0`. -/
def smallEtaleDerivedTensorSingleUnitIso
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj
      ((HomologicalComplex.single (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
        (ComplexShape.up ℤ) 0).obj (structureSheafModule B S hS X))) ≅ E :=
  ((smallEtaleDerivedTensor B S hS X).obj E).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (structureSheafModule B S hS X)).symm ≪≫
    (smallEtaleDerivedTensorProduct B S hS X).unitComplexNatIso.app E

/-- **The base change map for a flat morphism.** For a cartesian square with `f` flat, quasi-compact
and quasi-separated and `E ∈ D_QCoh(𝒪_X)`, the base change map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an
isomorphism. This is the case `𝒢^• = 𝒪_X` of [Stacks, Tag 0A1K]. -/
theorem isIso_smallEtaleDerivedBaseChangeMap_of_isFlat
    (sq : IsPullback g' f' f g) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (hfl : IsFlat B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  let G := (HomologicalComplex.single (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (ComplexShape.up ℤ) 0).obj (structureSheafModule B S hS X)
  have hG : ∀ i : ℤ, 0 < i → IsZero (G.X i) := fun i hi ↦
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hi.ne'
  have h := isIso_smallEtaleDerivedBaseChangeComp_derivedTensor sq hfqc hfqs E hE G ⟨0, hG⟩
    (fun n ↦ HomologicalComplex.prop_single_obj_X _ SheafOfModules.IsQuasicoherentOnSite
      (fun _ ↦ SheafOfModules.IsQuasicoherentOnSite.of_isZero)
      (fun _ _ ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso)
      (SheafOfModules.isQuasicoherentOnSite_unit _) n 0)
    (fun n ↦ HomologicalComplex.prop_single_obj_X _ (fun N ↦ IsFlatOver B S hS X.2 f.hom N)
      (fun _ ↦ isFlatOver_of_isZero B S hS f) (fun _ _ ↦ IsFlatOver.of_iso B S hS X.2)
      (isFlatOver_structureSheafModule B S hS f hfl) n 0)
  have : CochainComplex.IsStrictlyLE G 0 := (CochainComplex.isStrictlyLE_iff G 0).2 hG
  have hc := isIso_smallEtaleDerivedModulePullbackQComparison_of_isFlat g' G 0 fun n ↦
    HomologicalComplex.prop_single_obj_X _ (fun N ↦
        AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
          (O := (smallEtaleRingedTopos B S hS X).O) N)
      (fun _ ↦ isFlat_of_isZero B S hS) (fun _ _ ↦ DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _)
      (DCAG.SheafOfModules.isFlat_unit (smallEtaleRingedSite B S hS X.1 X.2).O) n 0
  let ψ := (smallEtaleDerivedPullbackTensorIso g').hom.app (E, DerivedCategory.Q.obj G) ≫
    ((smallEtaleDerivedTensor B S hS X').obj
      ((smallEtaleDerivedModulePullback B S hS g').obj E)).map
      (smallEtaleDerivedModulePullbackQComparison g' G)
  have : IsIso ψ := @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@Functor.map_isIso _ _ _ _ _ _ _ _ hc)
  rw [← smallEtaleDerivedBaseChangeComp_id]
  exact (isIso_smallEtaleDerivedBaseChangeComp_iff_of_iso B S hS f g f' g' sq.w _ _ ψ _ _ (𝟙 _)
    (smallEtaleDerivedTensorSingleUnitIso E) ((asIso ψ).symm ≪≫ (smallEtaleDerivedModulePullback
      B S hS g').mapIso (smallEtaleDerivedTensorSingleUnitIso E)) (by simp)).1 h

end Single

end AlgebraicGeometry.Space
