/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/AffineMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# The derived direct image along an affine morphism

For an affine morphism of schemes `f`, a complex `K` of quasi-coherent modules computes its derived
direct image: `f_*K = Rf_*K`.

## Main results

* `AlgebraicGeometry.rightAcyclic_pushforward_of_isAffineHom`: quasi-coherent modules are right
  acyclic for `f_*`.
* `AlgebraicGeometry.isIso_pushforwardToRightDerived_of_isAffine`: `f_*K = Rf_*K`.

## References

* [Stacks Project, Tag 0G9R](https://stacks.math.columbia.edu/tag/0G9R)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- A quasi-coherent module is right acyclic for direct image along an affine morphism. -/
@[ega "II 5.2.2" "a ⇒ c, a ⇒ c'", ega "III 1.3.2"]
theorem rightAcyclic_pushforward_of_isAffineHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (M : X.Modules) [M.IsQuasicoherent] :
    (Scheme.Modules.pushforward f).rightAcyclic M := by
  have hfin : PreservesFiniteLimits (Scheme.Modules.pushforward f) := inferInstance
  refine (((Scheme.Modules.pushforward f).rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
    M).2 hfin).mpr fun i hi ↦ ?_
  exact DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom f M i hi

/-- If `RF` is a right derived functor of `G` and `G'` is the composite of `G` with an equivalence
`E`, then `RF ⋙ E` is a right derived functor of `G'`. -/
private theorem isRightDerivedFunctor_comp_of_iso {C D H H' : Type*} [Category* C] [Category* D]
    [Category* H] [Category* H'] {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W]
    {G : C ⥤ H} {RF : D ⥤ H} (α : G ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W] (E : H ≌ H')
    {G' : C ⥤ H'} (e : G ⋙ E.functor ≅ G') :
    (RF ⋙ E.functor).IsRightDerivedFunctor
      (e.inv ≫ Functor.whiskerRight α E.functor ≫ (Functor.associator L RF E.functor).hom) W := by
  let β := Functor.whiskerRight α E.functor ≫ (Functor.associator L RF E.functor).hom
  have hβ : (RF ⋙ E.functor).IsRightDerivedFunctor β W := by
    dsimp only [β]
    infer_instance
  refine (Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ _ W).mpr
    ((Functor.isLeftKanExtension_iff_of_iso₂ β (e.inv ≫ β) e (Iso.refl _) ?_).mp
      ((Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ β W).mp hβ))
  rw [Iso.refl_hom, Functor.whiskerLeft_id', Category.comp_id, Iso.hom_inv_id_assoc]

/-- For `f` affine and `K` a complex of quasi-coherent modules, the map `f_*K ⟶ Rf_*K` is an
isomorphism, for each right derived functor `Rf_*` of `f_*`. -/
private theorem isIso_app_of_isRightDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [HasDerivedCategory Y.Modules]
    {RF : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules}
    (α : (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]
    (K : CochainComplex X.Modules ℤ) (hK : ∀ i, (K.X i).IsQuasicoherent) :
    IsIso (α.app ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) := by
  let Qhg := DerivedCategory.Qh (C := Y.Modules)
  let P := (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ)
  let : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  let Qhs := DerivedCategory.Qh (C := Y.Modules)
  let E := Localization.uniq Qhg Qhs (HomotopyCategory.quasiIso Y.Modules (ComplexShape.up ℤ))
  let e : (P ⋙ Qhg) ⋙ E.functor ≅ P ⋙ Qhs :=
    Functor.associator P Qhg E.functor ≪≫
      Functor.isoWhiskerLeft P (Localization.compUniqFunctor Qhg Qhs
        (HomotopyCategory.quasiIso Y.Modules (ComplexShape.up ℤ)))
  have := isRightDerivedFunctor_comp_of_iso
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) α E e
  have hcomp := isIso_to_rightDerived_of_termwise_acyclic f K hK
    (fun n ↦ have := hK n; rightAcyclic_pushforward_of_isAffineHom f (K.X n)) (RF ⋙ E.functor)
    (e.inv ≫ Functor.whiskerRight α E.functor ≫
      (Functor.associator _ RF E.functor).hom)
  have : IsIso (E.functor.map (α.app ((HomotopyCategory.quotient _ _).obj K))) :=
    (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp hcomp)
  exact isIso_of_fully_faithful E.functor _

end Standard

/-- **[Stacks, Tag 0G9R].** Let `f : X ⟶ Y` be an affine morphism of schemes and `K` a complex of
quasi-coherent `𝒪_X`-modules. Then `f_*K = Rf_*K`: the right derived direct image is defined at `K`,
and the map to it from the termwise direct image is an isomorphism. -/
@[stacks 0G9R]
theorem isIso_pushforwardToRightDerived_of_isAffine
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [HasDerivedCategory Y.Modules]
    (K : HomologicalComplex X.Modules (ComplexShape.up ℤ))
    (hK : ∀ i, (K.X i).IsQuasicoherent) :
    ((Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).ComputesRightDerived
        (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K) := by
  let : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  let G := (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh (C := Y.Modules)
  let W := HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)
  let Q := HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := X.Modules)
  obtain ⟨hG, hGiso⟩ :=
    Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      G (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)
  let RF := G.totalRightDerived L W
  let α := G.totalRightDerivedUnit L W
  refine (Functor.computesRightDerived_iff_isIso_app G L RF W α (Q.obj K) ?_).2
    (isIso_app_of_isRightDerivedFunctor f α K hK)
  intro Z
  obtain ⟨K', rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  refine ⟨Q.obj ((DCAG.Injectives.kInjectiveResolutionFunctor X.Modules).obj K'),
    Q.map ((DCAG.Injectives.kInjectiveResolutionInclusion X.Modules).app K'), ?_, ?_⟩
  · change HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)
      (Q.map ((DCAG.Injectives.kInjectiveResolutionInclusion X.Modules).app K'))
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact DCAG.Injectives.kInjectiveResolutionInclusion_quasiIso X.Modules K'
  · exact hGiso L RF α _ inferInstance

end AlgebraicGeometry
