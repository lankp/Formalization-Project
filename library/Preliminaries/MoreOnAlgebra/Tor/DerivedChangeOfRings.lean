/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedChangeOfRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctorLargeUniverse

/-!
# Derived tensor product and change of rings

Let `f : R →+* A` be a homomorphism of commutative rings and `N` a complex of `A`-modules.
Tensoring over `R` with `N` has an exact left derived functor `- ⊗ᴸ_R N` from `D(R)` to `D(A)`, and
`K ⊗ᴸ_R N = (K ⊗ᴸ_R A) ⊗ᴸ_A N`.  The three functors come with their comparisons with the functors
on complexes, which determine this isomorphism.  The universes of the two rings and of the modules
are independent, and the models of the derived categories are arguments.

## Main definitions

* `CochainComplex.DerivedTensor.DerivedTensorChangeOfRings`: the three functors, their comparisons
  and the isomorphism.
* `CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings`: a choice of them.
* `CochainComplex.DerivedTensor.DerivedTensorChangeOfRings.map`: the map `- ⊗ᴸ_R L ⟶ - ⊗ᴸ_R N` of a
  map `L ⟶ N`.
* `CochainComplex.DerivedTensor.tensorUnderlyingIso`: `(K ⊗_R A) ⊗_A N` is `K ⊗_R N` as a complex of
  `R`-modules.

## Main results

* `CochainComplex.DerivedTensor.DerivedTensorChangeOfRings.isIso_alphaF`: K-flat complexes compute
  `- ⊗ᴸ_R N`.
* `CochainComplex.DerivedTensor.DerivedTensorChangeOfRings.isLeftDerivedF`: `- ⊗ᴸ_R N` is a left
  derived functor.
* `CochainComplex.DerivedTensor.DerivedTensorChangeOfRings.nonempty_iso`: `- ⊗ᴸ_R N` is any derived
  extension of scalars followed by the derived tensor product with `N` over `A`.

## References

* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory
open CochainComplex.Tor (moduleTensorBifunctor)

universe uR uA u v w wR wA

namespace CochainComplex.DerivedTensor

section Tensor

variable {R : Type u} [CommRing R] (N : CochainComplex (ModuleCat.{max u v} R) ℤ)

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

/-- Tensoring with `N` on the left is tensoring with `N` on the right. -/
def tensorFlipNatIso : CochainComplex.tleftCochain N ≅ tensorRightLarge.{u, v} N :=
  NatIso.ofComponents (tensorFlipIso N) (tensorFlipIso_naturality N)

variable {N} in
/-- The map `- ⊗ N ⟶ - ⊗ N'` of a map `N ⟶ N'`.  An abbreviation, so that the lemmas on
`map₂CochainComplex` apply. -/
abbrev tensorRightLargeMap {N' : CochainComplex (ModuleCat.{max u v} R) ℤ} (r : N ⟶ N') :
    tensorRightLarge.{u, v} N ⟶ tensorRightLarge.{u, v} N' :=
  (curriedTensor (ModuleCat.{max u v} R)).map₂CochainComplex.flip.map r

variable [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- Tensoring with `N` on the homotopy category, followed by the localization. -/
private abbrev tensorHomotopy :
    HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ) ⥤ DerivedCategory (ModuleCat.{max u v} R) :=
  CochainComplex.tright N ⋙ DerivedCategory.Qh

/-- `tensorHomotopy` on complexes. -/
private def tensorHomotopyFactors :
    HomotopyCategory.quotient _ _ ⋙ tensorHomotopy N ≅ CochainComplex.trightCochain N ⋙
      DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (eqToIso (CochainComplex.descendF_comp_quotient (CochainComplex.trightCochain N)
      (CochainComplex.trightCochain_preservesHomotopyRel N))) DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (CochainComplex.trightCochain N) (DerivedCategory.quotientCompQhIso _)

private lemma isIso_tensorHomotopy_map {X Y : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)}
    (s : X ⟶ Y) (hs : HomotopyCategory.quasiIso _ (.up ℤ) s)
    (hX : CochainComplex.KFlat X.as) (hY : CochainComplex.KFlat Y.as) :
    IsIso ((tensorHomotopy N).map s) := by
  obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
  have : QuasiIso s := (HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 hs
  have h : QuasiIso ((CochainComplex.tleftCochain N).map s) := quasiIso_tleftCochain_map s hX hY N
  have : QuasiIso ((CochainComplex.trightCochain N).map s) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (tensorFlipIso N _) (tensorFlipIso N _)
      (tensorFlipIso_naturality N s).symm)).1 h
  exact (NatIso.isIso_map_iff (tensorHomotopyFactors N) s).2
    (inferInstanceAs (IsIso (DerivedCategory.Q.map _)))

/-- The comparison of a left derived functor of `- ⊗ N` is invertible on K-flat complexes. -/
private lemma isIso_tensorCounit_app_of_kFlat
    (G : DerivedCategory (ModuleCat.{max u v} R) ⥤ DerivedCategory (ModuleCat.{max u v} R))
    (α : DerivedCategory.Q ⋙ G ⟶ tensorRightLarge.{u, v} N ⋙ DerivedCategory.Q)
    [G.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso _ (.up ℤ))]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) : IsIso (α.app K) :=
  KFlatDerived.isIso_app_of_kFlat.{v, u} _ (tensorHomotopy N) (tensorHomotopyFactors N)
    (isIso_tensorHomotopy_map N) G α K hK

/-- The derived tensor product with `N` is a left derived functor of `- ⊗ N`.  For the comparison,
`N` is replaced by a K-flat resolution. -/
lemma exists_isLeftDerivedFunctor_derivedTensorProduct :
    ∃ α : DerivedCategory.Q ⋙ derivedTensorProduct.{u, v} (DerivedCategory.Q.obj N) ⟶
        tensorRightLarge.{u, v} N ⋙ DerivedCategory.Q,
      (derivedTensorProduct (DerivedCategory.Q.obj N)).IsLeftDerivedFunctor α
        (HomologicalComplex.quasiIso _ (.up ℤ)) := by
  obtain ⟨P, r, hP, _, _, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution N
  let t := tensorRightLargeMap r
  let e : derivedTensorProduct.{u, v} (DerivedCategory.Q.obj N) ≅
      derivedTensorProduct.{u, v} (DerivedCategory.Q.obj P) :=
    (KFlatBifunctor.derivedBifunctor (moduleTensorBifunctor.{u, v} R)).flip.mapIso
      (asIso (DerivedCategory.Q.map r)).symm
  refine ⟨whiskerLeft _ e.hom ≫ (derivedTensorProductQIso P hP).hom ≫
      whiskerRight t DerivedCategory.Q,
    KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat.{v, u} _ (tensorHomotopy N)
      (tensorHomotopyFactors N) _ _ fun K hK ↦ ?_⟩
  have : QuasiIso (t.app K) := quasiIso_tleft_map_of_kFlat K hK r
  exact inferInstanceAs (IsIso (e.hom.app (DerivedCategory.Q.obj K) ≫
    (derivedTensorProductQIso P hP).hom.app K ≫ DerivedCategory.Q.map (t.app K)))

end Tensor

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]

set_option backward.isDefEq.respectTransparency false in
/-- The complex of `R`-modules `(K ⊗_R A) ⊗_A N` is `K ⊗_R N`. -/
def tensorUnderlyingIso (f : R →+* A) (N : CochainComplex (ModuleCat.{max v uR uA} A) ℤ) :
    (extendScalarsLarge.{v, uR, uA} f ⋙ tensorRightLarge.{uA, max v uR} N) ⋙
        restrictScalarsLarge.{v, uR, uA} f ≅
      tensorRightLarge.{uR, max v uA} ((restrictScalarsLarge.{v, uR, uA} f).obj N) :=
  letI := ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA} (R := R)
  letI := ModuleCat.liftedModuleMonoidal.{uR, max v uA} (R := R)
  haveI := ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA} (R := R)
  isoWhiskerRight (isoWhiskerLeft (extendScalarsLarge.{v, uR, uA} f)
      (tensorFlipNatIso.{uA, max v uR} N).symm) (restrictScalarsLarge.{v, uR, uA} f) ≪≫
    NatIso.ofComponents (G :=
      CochainComplex.tleftCochain ((restrictScalarsLarge.{v, uR, uA} f).obj N))
      (fun K ↦ CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso.{uR, uA, v} f K N)
      (fun g ↦ CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso_naturality.{uR, uA, v}
        f g N) ≪≫
    tensorFlipNatIso.{uR, max v uA} ((restrictScalarsLarge.{v, uR, uA} f).obj N)

/-- The derived tensor product `- ⊗ᴸ_R N` from `D(R)` to `D(A)` and its isomorphism with
`(- ⊗ᴸ_R A) ⊗ᴸ_A N`. -/
structure DerivedTensorChangeOfRings (f : R →+* A)
    (N : CochainComplex (ModuleCat.{max v uR uA} A) ℤ)
    [HasDerivedCategory.{wR} (ModuleCat.{max v uR uA} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max v uR uA} A)] where
  /-- The functor `- ⊗_R N` from complexes of `R`-modules to complexes of `A`-modules. -/
  directTensor : CochainComplex (ModuleCat.{max v uR uA} R) ℤ ⥤
    CochainComplex (ModuleCat.{max v uR uA} A) ℤ
  /-- As a complex of `R`-modules, its value is the tensor product over `R`. -/
  directTensorUnderlying : directTensor ⋙ restrictScalarsLarge f ≅
    tensorRightLarge.{uR, max v uA} ((restrictScalarsLarge f).obj N)
  /-- The isomorphism `K ⊗_R N = (K ⊗_R A) ⊗_A N` of complexes. -/
  directTensorComparison : directTensor ≅ extendScalarsLarge f ⋙ tensorRightLarge.{uA, max v uR} N
  /-- The functor `- ⊗ᴸ_R N`. -/
  F : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA} A)
  /-- The functor `- ⊗ᴸ_R A`. -/
  B : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA} A)
  /-- The functor `- ⊗ᴸ_A N`. -/
  G : DerivedCategory (ModuleCat.{max v uR uA} A) ⥤
    DerivedCategory (ModuleCat.{max v uR uA} A)
  /-- The functor `- ⊗ᴸ_R N` commutes with shifts. -/
  commShift : F.CommShift ℤ
  /-- The functor `- ⊗ᴸ_R N` is exact. -/
  isTriangulated : letI := commShift; F.IsTriangulated
  /-- The comparison of `- ⊗ᴸ_R N` with `- ⊗_R N`. -/
  alphaF : DerivedCategory.Q ⋙ F ⟶ directTensor ⋙ DerivedCategory.Q
  /-- The comparison of `- ⊗ᴸ_R A` with extension of scalars. -/
  alphaB : DerivedCategory.Q ⋙ B ⟶ extendScalarsLarge f ⋙ DerivedCategory.Q
  /-- The comparison of `- ⊗ᴸ_A N` with `- ⊗_A N`. -/
  alphaG : DerivedCategory.Q ⋙ G ⟶ tensorRightLarge.{uA, max v uR} N ⋙ DerivedCategory.Q
  /-- `B` is the left derived functor of extension of scalars. -/
  isLeftDerivedB : B.IsLeftDerivedFunctor alphaB
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))
  /-- `G` is the left derived functor of `- ⊗_A N`. -/
  isLeftDerivedG : G.IsLeftDerivedFunctor alphaG
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} A) (ComplexShape.up ℤ))
  /-- The isomorphism `K ⊗ᴸ_R N = (K ⊗ᴸ_R A) ⊗ᴸ_A N`. -/
  changeOfRings : F ≅ B ⋙ G
  /-- The isomorphism is compatible with the comparisons. -/
  changeOfRings_coherence :
    Functor.whiskerLeft DerivedCategory.Q changeOfRings.hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight alphaB G ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (extendScalarsLarge f) alphaG ≫
        (Functor.associator _ _ _).inv =
      alphaF ≫ Functor.whiskerRight directTensorComparison.hom DerivedCategory.Q

attribute [instance] DerivedTensorChangeOfRings.isLeftDerivedB
  DerivedTensorChangeOfRings.isLeftDerivedG DerivedTensorChangeOfRings.commShift
  DerivedTensorChangeOfRings.isTriangulated

namespace DerivedTensorChangeOfRings

variable {f : R →+* A} {L N : CochainComplex (ModuleCat.{max v uR uA} A) ℤ}
  [HasDerivedCategory.{wR} (ModuleCat.{max v uR uA} R)]
  [HasDerivedCategory.{wA} (ModuleCat.{max v uR uA} A)]

/-- The comparison of `- ⊗ᴸ_R N` with `(- ⊗_R A) ⊗_A N`. -/
def directCounit (T : DerivedTensorChangeOfRings f N) :
    DerivedCategory.Q ⋙ T.F ⟶
      (extendScalarsLarge f ⋙ tensorRightLarge.{uA, max v uR} N) ⋙ DerivedCategory.Q :=
  T.alphaF ≫ whiskerRight T.directTensorComparison.hom DerivedCategory.Q

variable (T : DerivedTensorChangeOfRings f N)

private lemma isIso_directCounit_app (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ)
    (hK : KFlat.{uR, max v uA} K) : IsIso (T.directCounit.app K) := by
  have := KFlatDerived.isIso_extensionCounit_app_of_kFlat f T.B T.alphaB K hK
  have := isIso_tensorCounit_app_of_kFlat.{uA, max v uR} N T.G T.alphaG _
    (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{uR, uA, v} f K hK)
  rw [directCounit, ← T.changeOfRings_coherence]
  simp only [NatTrans.comp_app, associator_inv_app, associator_hom_app, whiskerRight_app,
    whiskerLeft_app, Category.id_comp, Category.comp_id]
  infer_instance

/-- K-flat complexes compute `- ⊗ᴸ_R N`. -/
lemma isIso_alphaF (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ)
    (hK : KFlat.{uR, max v uA} K) : IsIso (T.alphaF.app K) := by
  have : IsIso (T.alphaF.app K ≫
      (whiskerRight T.directTensorComparison.hom DerivedCategory.Q).app K) :=
    T.isIso_directCounit_app K hK
  exact IsIso.of_isIso_comp_right _
    ((whiskerRight T.directTensorComparison.hom DerivedCategory.Q).app K)

/-- `(- ⊗_R A) ⊗_A N` factors through the homotopy category. -/
private def directHomotopyFactors :
    HomotopyCategory.quotient _ _ ⋙
        ((ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomotopyCategory (.up ℤ) ⋙
          tensorHomotopy.{uA, max v uR} N) ≅
      (extendScalarsLarge f ⋙ tensorRightLarge.{uA, max v uR} N) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight ((ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomotopyCategoryFactors
      (.up ℤ)) (tensorHomotopy.{uA, max v uR} N) ≪≫ Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (extendScalarsLarge f) (tensorHomotopyFactors.{uA, max v uR} N) ≪≫
    (Functor.associator _ _ _).symm

/-- `- ⊗ᴸ_R N` is the left derived functor of `(- ⊗_R A) ⊗_A N`. -/
instance isLeftDerived_directCounit : T.F.IsLeftDerivedFunctor T.directCounit
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ)) :=
  KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat.{max v uA, uR} _ _ directHomotopyFactors T.F
    T.directCounit T.isIso_directCounit_app

/-- `- ⊗ᴸ_R N` is the left derived functor of `- ⊗_R N`. -/
instance isLeftDerivedF : T.F.IsLeftDerivedFunctor T.alphaF
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ)) :=
  KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat.{max v uA, uR} _ _
    (directHomotopyFactors ≪≫ isoWhiskerRight T.directTensorComparison.symm DerivedCategory.Q) T.F
    T.alphaF T.isIso_alphaF

/-- `- ⊗ᴸ_R N` is a derived extension of scalars followed by the derived tensor product with `N`
over `A`. -/
lemma nonempty_iso (B : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA} A))
    (α : DerivedCategory.Q ⋙ B ⟶ extendScalarsLarge f ⋙ DerivedCategory.Q)
    [B.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))] :
    Nonempty (T.F ≅ B ⋙ derivedTensorProduct.{uA, max v uR} (DerivedCategory.Q.obj N)) :=
  have ⟨β, _⟩ := exists_isLeftDerivedFunctor_derivedTensorProduct.{uA, max v uR} N
  ⟨T.changeOfRings ≪≫ isoWhiskerRight
      (leftDerivedUnique T.B B α T.alphaB (HomologicalComplex.quasiIso _ _)).symm T.G ≪≫
    isoWhiskerLeft B (leftDerivedUnique T.G _ β T.alphaG (HomologicalComplex.quasiIso _ _)).symm⟩

/-- The map `- ⊗_R L ⟶ - ⊗_R N` of a map `L ⟶ N`. -/
def directTensorMap (S : DerivedTensorChangeOfRings f L)
    (T : DerivedTensorChangeOfRings f N) (r : L ⟶ N) : S.directTensor ⟶ T.directTensor :=
  S.directTensorComparison.hom ≫
    Functor.whiskerLeft (extendScalarsLarge.{v} f) (tensorRightLargeMap.{uA, max v uR} r) ≫
    T.directTensorComparison.inv

/-- The map `- ⊗ᴸ_R L ⟶ - ⊗ᴸ_R N` of a map `L ⟶ N`. -/
def map (S : DerivedTensorChangeOfRings f L)
    (T : DerivedTensorChangeOfRings f N) (r : L ⟶ N) : S.F ⟶ T.F :=
  Functor.leftDerivedNatTrans S.F T.F S.alphaF T.alphaF
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))
    (whiskerRight (S.directTensorMap T r) DerivedCategory.Q)

/-- The map is compatible with the comparisons. -/
@[reassoc]
theorem map_fac (S : DerivedTensorChangeOfRings f L)
    (T : DerivedTensorChangeOfRings f N) (r : L ⟶ N) :
    whiskerLeft DerivedCategory.Q (S.map T r) ≫ T.alphaF =
      S.alphaF ≫ whiskerRight (S.directTensorMap T r) DerivedCategory.Q :=
  Functor.leftDerivedNatTrans_fac _ _ _ _ _ _

end DerivedTensorChangeOfRings

variable (f : R →+* A) (N : CochainComplex (ModuleCat.{max v uR uA} A) ℤ)
  [HasDerivedCategory.{wR} (ModuleCat.{max v uR uA} R)]
  [HasDerivedCategory.{wA} (ModuleCat.{max v uR uA} A)]

private lemma nonempty_derivedTensorChangeOfRings : Nonempty (DerivedTensorChangeOfRings f N) := by
  obtain ⟨α, hα⟩ := exists_isLeftDerivedFunctor_derivedTensorProduct.{uA, max v uR} N
  let M := DerivedCategory.Q.obj N
  let B := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uR, uA, v} f
  let αB : DerivedCategory.Q ⋙ B.functor ⟶ extendScalarsLarge f ⋙ DerivedCategory.Q :=
    B.comparison
  exact ⟨{
    directTensor := extendScalarsLarge f ⋙ tensorRightLarge.{uA, max v uR} N
    directTensorUnderlying := tensorUnderlyingIso f N
    directTensorComparison := Iso.refl _
    F := B.functor ⋙ derivedTensorProduct M
    B := B.functor
    G := derivedTensorProduct M
    commShift := inferInstance
    isTriangulated := inferInstance
    alphaF := (Functor.associator _ _ _).inv ≫ whiskerRight αB (derivedTensorProduct M) ≫
      (Functor.associator _ _ _).hom ≫ whiskerLeft (extendScalarsLarge f) α ≫
      (Functor.associator _ _ _).inv
    alphaB := αB
    alphaG := α
    isLeftDerivedB := B.isLeftDerived
    isLeftDerivedG := hα
    changeOfRings := Iso.refl _
    changeOfRings_coherence := by
      rw [Iso.refl_hom, Iso.refl_hom, whiskerRight_id', Category.comp_id]
      exact Category.id_comp _ }⟩

/-- A derived tensor product `- ⊗ᴸ_R N` from `D(R)` to `D(A)` with its isomorphism with
`(- ⊗ᴸ_R A) ⊗ᴸ_A N`. -/
@[stacks 06Y6, no_expose]
def canonicalDerivedTensorChangeOfRings : DerivedTensorChangeOfRings f N :=
  Classical.choice (nonempty_derivedTensorChangeOfRings f N)

end CochainComplex.DerivedTensor

end
