/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/TensorProduct/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Tensor products of quasi-coherent modules

## Main definitions

* `DCAG.SheafOfModules.TensorProduct.presentationOfExact`: an exact sequence `A ⟶ B ⟶ F ⟶ 0` in
  which `A` and `B` are isomorphic to free modules is a presentation of `F`.
* `DCAG.SheafOfModules.TensorProduct.tensorPresentation`: the presentation of `F ⊗ G` with the
  products of generators of `F` and `G` as generators, and the products of a relation of one with a
  generator of the other as relations.
* `AlgebraicGeometry.presheafModuleRestriction`: restriction to an open `U` of a presheaf of
  `𝒪_X`-modules: the pushforward of presheaves of modules along `CategoryTheory.Over.forget U`.
* `AlgebraicGeometry.tensorPresheafRestrictionIso`: the presheaf tensor product on `U` of the
  restrictions of `F` and `G` is the restriction to `U` of their presheaf tensor product.
* `AlgebraicGeometry.tensorSheafRestrictionValIso`: the restriction to `U` of the presheaf
  underlying `F ⊗_{𝒪_X} G` is the restriction of the sheafification of the presheaf tensor product.
* `AlgebraicGeometry.tensorRestrictionPresheafHom`: the comparison from the presheaf tensor product
  formed on `U` to the restriction to `U` of the tensor product sheaf.
* `AlgebraicGeometry.tensorRestrictionMap`: the morphism from the tensor product sheaf formed on `U`
  to the restriction to `U` of the tensor product sheaf, obtained from
  `tensorRestrictionPresheafHom` by the sheafification adjunction.
* `AlgebraicGeometry.tensorRestrictionIso`: the restriction to an open `U` of the tensor product of
  two sheaves of modules is the tensor product, formed on `U`, of their restrictions.

## Main results

* `DCAG.SheafOfModules.TensorProduct.presentation_exact`: the sequence of relations, generators and
  `F` of a presentation of `F` is exact.
* `AlgebraicGeometry.isIso_tensorRestrictionMap`: `tensorRestrictionMap` is an isomorphism.
* `AlgebraicGeometry.tensorSheaf_isQuasicoherent`: the tensor product of two quasi-coherent modules
  on a ringed space is quasi-coherent.

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
-/

@[expose] public section
open CategoryTheory MonoidalCategory Limits
open DCAG.SheafOfModules.TensorPresentations
universe v u w

namespace DCAG.SheafOfModules.TensorProduct

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [UnivLE.{max v u, w}]
  [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [HasSheafify J AddCommGrpCat.{w}]
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

/-- Coproducts of presheaves of modules over the underlying ring sheaf, named directly so that
instance search does not have to find them through the sheaf-of-rings coercion. -/
instance (R : Sheaf J CommRingCat.{w}) :
    HasColimitsOfSize.{w, w} (PresheafOfModules.{w} (Tensor.ringSheaf R).obj) :=
  ⟨fun K _ ↦ PresheafOfModules.hasColimitsOfShape _ K⟩

/-- Coproducts of sheaves of modules over the underlying ring sheaf, named directly for the same
reason. -/
instance (R : Sheaf J CommRingCat.{w}) (K : Type w) :
    HasColimitsOfShape (Discrete K) (SheafOfModules.{w} (Tensor.ringSheaf R)) := by
  have : HasColimitsOfShape (Discrete K) (PresheafOfModules.{w} (Tensor.ringSheaf R).obj) :=
    PresheafOfModules.hasColimitsOfShape _ _
  exact SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    _ _

/-- The tensor product of two free sheaves of modules is free. -/
noncomputable def freeTensorIso (R : Sheaf J CommRingCat.{w}) (I K : Type w) :
    ((Tensor.sheafTensor.{u, v, w, w, w} R).obj
      (SheafOfModules.free (R := Tensor.ringSheaf R) I)).obj
        (SheafOfModules.free (R := Tensor.ringSheaf R) K) ≅
      SheafOfModules.free (R := Tensor.ringSheaf R) (I × K) := by
  let Rsh := Tensor.ringSheaf R
  let L :=
    (DCAG.SheafOfModules.Tensor.sheafTensor (J := J) (R)).obj (SheafOfModules.free (R := Rsh) I)
  haveI : PreservesColimitsOfSize.{w, w} L :=
    DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits J R _
  let e₁ : L.obj (SheafOfModules.free (R := Rsh) K) ≅
      ∐ fun (_ : K) ↦ L.obj (SheafOfModules.unit Rsh) :=
    PreservesCoproduct.iso L (fun (_ : K) ↦ SheafOfModules.unit Rsh)
  let e₂ : L.obj (SheafOfModules.unit Rsh) ≅ SheafOfModules.free (R := Rsh) I :=
    (Tensor.sheafification R).mapIso (ρ_ (SheafOfModules.free (R := Rsh) I).val) ≪≫
      (asIso (Tensor.sheafificationAdjunction R).counit).app _
  let e₃ : (∐ fun (_ : K) ↦ SheafOfModules.free (R := Rsh) I) ≅
      SheafOfModules.free (R := Rsh) (K × I) := by
    let FF := SheafOfModules.freeFunctor (R := Rsh)
    let cop : FF.obj (∐ fun (_ : K) ↦ I) ≅ ∐ fun (_ : K) ↦ FF.obj I :=
      PreservesCoproduct.iso FF (fun (_ : K) ↦ I)
    let et : (∐ fun (_ : K) ↦ I) ≅ K × I :=
      CategoryTheory.Limits.Types.coproductIso (fun (_ : K) ↦ I) ≪≫
        Equiv.toIso (Equiv.sigmaEquivProd K I)
    exact cop.symm ≪≫ FF.mapIso et
  exact e₁ ≪≫ Sigma.whiskerEquiv (Equiv.refl K) (fun _ ↦ e₂.symm) ≪≫ e₃ ≪≫
    (SheafOfModules.freeFunctor (R := Rsh)).mapIso (Equiv.toIso (Equiv.prodComm K I))

section Presentation

variable {R : Sheaf J RingCat.{w}} {F : SheafOfModules.{w} R}

omit [UnivLE.{max v u, w}] [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The sequence of relations, generators and `F` of a presentation of `F` is exact. -/
theorem presentation_exact (P : F.Presentation) :
    (ComposableArrows.mk₂ (P.relations.π ≫ kernel.ι P.generators.π) P.generators.π).Exact := by
  have h : (P.relations.π ≫ kernel.ι P.generators.π) ≫ P.generators.π = 0 := by
    rw [Category.assoc, kernel.condition, comp_zero]
  have hs : (ShortComplex.mk _ _ h).Exact := by
    apply ShortComplex.exact_of_g_is_cokernel
    convert P.isColimit using 1
  exact hs.exact_toComposableArrows

omit [UnivLE.{max v u, w}] [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- An exact sequence `A ⟶ B ⟶ F ⟶ 0` in which `A` and `B` are isomorphic to free modules is a
presentation of `F`. -/
noncomputable def presentationOfExact {A B : SheafOfModules.{w} R} {I K : Type w} {r : A ⟶ B}
    {p : B ⟶ F} (h : (ComposableArrows.mk₂ r p).Exact) [Epi p]
    (e : A ≅ SheafOfModules.free I) (e' : B ≅ SheafOfModules.free K) : F.Presentation :=
  have hz : r ≫ p = 0 := h.zero 0
  have hz' : (e.inv ≫ r ≫ e'.hom) ≫ e'.inv ≫ p = 0 := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hz, comp_zero]
  SheafOfModules.presentationOfIsCokernelFree (e.inv ≫ r ≫ e'.hom) (e'.inv ≫ p) hz' <|
    ((ShortComplex.mk _ _ hz').exact_and_epi_g_iff_g_is_cokernel.mp
      ((ShortComplex.exact_and_epi_g_iff_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk r p hz)
        (S₂ := ShortComplex.mk _ _ hz') e e' (Iso.refl _) (by simp) (by simp))).mp
        ⟨h.exact 0, ‹_›⟩)).some

end Presentation

/-- The presentation of `F ⊗ G` with the products of generators of `F` and `G` as generators, and
the products of a relation of one with a generator of the other as relations. -/
noncomputable def tensorPresentation
    {F G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (P : F.Presentation) (Q : G.Presentation) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ⟨𝒪,
        Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat) (h𝒪)⟩).obj (F)).obj
        (G))).Presentation := by
  let R : Sheaf J CommRingCat.{w} :=
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp J 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩
  letI : Epi P.generators.π := P.generators.epi
  letI : Epi Q.generators.π := Q.generators.epi
  have hEpi := tensorSheafMapOnSite_epi 𝒪 h𝒪 P.generators.π Q.generators.π
  let e : (SheafOfModules.free (P.relations.I × Q.generators.I) :
        SheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) ⊞
      SheafOfModules.free (P.generators.I × Q.relations.I) ≅
      SheafOfModules.free ((P.relations.I × Q.generators.I) ⊕ (P.generators.I × Q.relations.I)) :=
    biprod.isoCoprod _ _ ≪≫ SheafOfModules.freeSumIso _ _
  exact presentationOfExact
    (exact_tensorSheaf_presentations_on_site 𝒪 h𝒪 _ _ _ _ (presentation_exact P)
      (presentation_exact Q))
    (biprod.mapIso (freeTensorIso R P.relations.I Q.generators.I)
      (freeTensorIso R P.generators.I Q.relations.I) ≪≫ e)
    (freeTensorIso R P.generators.I Q.generators.I)

end DCAG.SheafOfModules.TensorProduct

namespace AlgebraicGeometry
open TopologicalSpace DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.SheafOfModules.TensorProduct

/-- Restriction to an open `U` of a presheaf of `𝒪_X`-modules: the pushforward of presheaves of
modules along `CategoryTheory.Over.forget U`. -/
noncomputable def presheafModuleRestriction (X : AlgebraicGeometry.RingedSpace.{u, u})
    (U : Opens X.carrier) :
    PresheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).obj ⥤
      PresheafOfModules.{u} (((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).over U).obj :=
  PresheafOfModules.pushforward (F := CategoryTheory.Over.forget U)
    (𝟙 (((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).over U).obj)

/-- The presheaf tensor product on `U` of the restrictions of `F` and `G` is the restriction to `U`
of their presheaf tensor product. -/
noncomputable def tensorPresheafRestrictionIso (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) :
    (PresheafOfModules.tensorObj (O := (X.sheaf.over U).obj) ((F.over U).val) ((G.over U).val)) ≅
      (presheafModuleRestriction X U).obj
        ((PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) (G.val))) :=
  PresheafOfModules.isoMk (fun _ ↦ Iso.refl _)

/-- The restriction to `U` of the presheaf underlying `F ⊗_{𝒪_X} G` is the restriction of the
sheafification of the presheaf tensor product. -/
noncomputable def tensorSheafRestrictionValIso (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) :
    (presheafModuleRestriction X U).obj
        ((SheafOfModules.forget ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
          ⋙
            PresheafOfModules.restrictScalars
              (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).obj)).obj
          ((DCAG.SheafOfModules.TensorStalkRingedSpace.sheafifyFunctor X).obj
            ((PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) (G.val))))) ≅
      (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
        (G))).over U).val :=
  (presheafModuleRestriction X U).mapIso
      ((SheafOfModules.forget ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).obj)).mapIso
        ((DCAG.SheafOfModules.Tensor.sheafificationIso X.sheaf).app
          (PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) (G.val)))) ≪≫
    PresheafOfModules.isoMk (fun _ ↦ Iso.refl _)

/-- The comparison from the presheaf tensor product formed on `U` to the restriction to `U` of the
tensor product sheaf. -/
noncomputable def tensorRestrictionPresheafHom
    (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) :
    (PresheafOfModules.tensorObj (O := (X.sheaf.over U).obj) ((F.over U).val) ((G.over U).val)) ⟶
      (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
          (G))).over U).val :=
  (tensorPresheafRestrictionIso X F G U).hom ≫
    (presheafModuleRestriction X U).map
      (DCAG.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X
        ((PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) (G.val)))) ≫
    (tensorSheafRestrictionValIso X F G U).hom

/-- The morphism from the tensor product sheaf formed on `U` to the restriction to `U` of the tensor
product sheaf, obtained from `tensorRestrictionPresheafHom` by the sheafification adjunction. -/
noncomputable def tensorRestrictionMap
    (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(X.sheaf.over U).obj,
        Presheaf.isSheaf_of_isSheaf_comp _ ((X.sheaf.over U).obj) (forget₂ CommRingCat RingCat)
        (((Presheaf.isSheaf_iff_isSheaf_comp
          ((Opens.grothendieckTopology X.carrier).over U) (X.sheaf.over U).obj
          (forget₂ CommRingCat RingCat)).mp (X.sheaf.over U).property))⟩).obj ((F.over U))).obj
        ((G.over U))) ⟶
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
        (G))).over U :=
  ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction (X.sheaf.over U)).homEquiv _ _).symm
    (tensorRestrictionPresheafHom X F G U)

/-- The restriction to `U` of the sheafification unit of a presheaf of modules is a local
isomorphism. -/
private theorem W_toPresheaf_map_sheafifyUnit (X : AlgebraicGeometry.RingedSpace.{u, u})
    (U : Opens X.carrier)
    (P : PresheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).obj) :
    ((Opens.grothendieckTopology X.carrier).over U).W ((PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)).obj).map
        ((presheafModuleRestriction X U).map
          (DCAG.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X P))) := by
  let J := Opens.grothendieckTopology X.carrier
  let f := (PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj).map
    (DCAG.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X P)
  have h : J.W f := J.W_toSheafify P.presheaf
  have := h.isLocallyInjective
  have := h.isLocallySurjective
  exact (GrothendieckTopology.W_iff_isLocallyBijective _ _).2
    ⟨Presheaf.isLocallyInjective_whisker (J.over U) J (CategoryTheory.Over.forget U) f,
      Presheaf.isLocallySurjective_whisker (J.over U) J (CategoryTheory.Over.forget U) f⟩

/-- `tensorRestrictionPresheafHom` is a local isomorphism. -/
private theorem W_toPresheaf_map_tensorRestrictionPresheafHom
    (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) :
    ((Opens.grothendieckTopology X.carrier).over U).W ((PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)).obj).map
        (tensorRestrictionPresheafHom X F G U)) := by
  let T := PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)).obj
  let W := ((Opens.grothendieckTopology X.carrier).over U).W (A := AddCommGrpCat.{u})
  let f := (presheafModuleRestriction X U).map
    (DCAG.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val))
  have h : T.map (tensorRestrictionPresheafHom X F G U) =
      T.map (tensorPresheafRestrictionIso X F G U).hom ≫ T.map f ≫
        T.map (tensorSheafRestrictionValIso X F G U).hom :=
    (T.map_comp _ _).trans (congrArg (T.map (tensorPresheafRestrictionIso X F G U).hom ≫ ·)
      (T.map_comp f (tensorSheafRestrictionValIso X F G U).hom))
  exact (congrArg (fun g ↦ W g) h).mpr (W.comp_mem _ _
    (W.of_isIso (T.mapIso (tensorPresheafRestrictionIso X F G U)).hom)
    (W.comp_mem _ _ (W_toPresheaf_map_sheafifyUnit X U _)
      (W.of_isIso (T.mapIso (tensorSheafRestrictionValIso X F G U)).hom)))

/-- The sheafification of `tensorRestrictionPresheafHom` is an isomorphism. -/
private theorem isIso_sheafification_map_tensorRestrictionPresheafHom
    (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) :
    IsIso ((DCAG.SheafOfModules.Tensor.sheafification (X.sheaf.over U)).map
      (tensorRestrictionPresheafHom X F G U)) := by
  let S := DCAG.SheafOfModules.Tensor.sheafification (X.sheaf.over U)
  let JU := (Opens.grothendieckTopology X.carrier).over U
  let γ := tensorRestrictionPresheafHom X F G U
  have hγ : JU.W ((PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U)).obj).map γ) :=
    W_toPresheaf_map_tensorRestrictionPresheafHom X F G U
  have : IsIso ((SheafOfModules.toSheaf _).map (S.map γ)) :=
    (NatIso.isIso_map_iff
      (DCAG.SheafOfModules.Tensor.sheafificationCompToSheaf (X.sheaf.over U)) γ).2
      ((JU.W_iff _).mp hγ)
  exact isIso_of_reflects_iso (S.map γ) (SheafOfModules.toSheaf _)

/-- `tensorRestrictionMap` is an isomorphism. -/
instance isIso_tensorRestrictionMap (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) : IsIso (tensorRestrictionMap X F G U) := by
  let M := (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G).over U
  have h : tensorRestrictionMap X F G U =
      (DCAG.SheafOfModules.Tensor.sheafification (X.sheaf.over U)).map
        (tensorRestrictionPresheafHom X F G U) ≫
      (DCAG.SheafOfModules.Tensor.sheafificationAdjunction (X.sheaf.over U)).counit.app M :=
    Adjunction.homEquiv_counit _ _ _ _
  rw [h]
  exact IsIso.comp_isIso' (isIso_sheafification_map_tensorRestrictionPresheafHom X F G U)
    (NatIso.isIso_app_of_isIso
      (DCAG.SheafOfModules.Tensor.sheafificationAdjunction (X.sheaf.over U)).counit M)

/-- The restriction to an open `U` of the tensor product of two sheaves of modules is the tensor
product, formed on `U`, of their restrictions. -/
noncomputable def tensorRestrictionIso
    (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    (U : Opens X.carrier) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
        (G))).over U ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(X.sheaf.over U).obj,
          Presheaf.isSheaf_of_isSheaf_comp _ ((X.sheaf.over U).obj) (forget₂ CommRingCat RingCat)
          (((Presheaf.isSheaf_iff_isSheaf_comp
          ((Opens.grothendieckTopology X.carrier).over U) (X.sheaf.over U).obj
          (forget₂ CommRingCat RingCat)).mp (X.sheaf.over U).property))⟩).obj
            ((F.over U))).obj ((G.over U))) :=
  (asIso (tensorRestrictionMap X F G U)).symm

/-- The tensor product of two quasi-coherent modules on a ringed space is quasi-coherent. -/
@[stacks 01CE "tensor_quasicoherent"]
instance tensorSheaf_isQuasicoherent (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))
    [F.IsQuasicoherent] [G.IsQuasicoherent] :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
        (G))).IsQuasicoherent := by
  let qF : SheafOfModules.QuasicoherentData.{u, u, u, u} F :=
    (SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := F)).some
  let qG : SheafOfModules.QuasicoherentData.{u, u, u, u} G :=
    (SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := G)).some
  have hF : TopologicalSpace.IsOpenCover qF.X := (Opens.coversTop_iff _ _).mp qF.coversTop
  have hG : TopologicalSpace.IsOpenCover qG.X := (Opens.coversTop_iff _ _).mp qG.coversTop
  let qT : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      (F)).obj (G))).QuasicoherentData :=
    { I := qF.I × qG.I
      X := fun ij ↦ qF.X ij.1 ⊓ qG.X ij.2
      coversTop := (Opens.coversTop_iff _ _).mpr <| top_unique fun x _ ↦ by
        obtain ⟨i, hi⟩ := hF.exists_mem x
        obtain ⟨j, hj⟩ := hG.exists_mem x
        exact Opens.mem_iSup.2 ⟨(i, j), hi, hj⟩
      presentation := fun ij ↦
        let e := tensorRestrictionIso X F G (qF.X ij.1 ⊓ qG.X ij.2)
        have : IsIso e.inv := e.isIso_inv
        (tensorPresentation (X.sheaf.over (qF.X ij.1 ⊓ qG.X ij.2)).obj
          ((Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)).mp
            (X.sheaf.over (qF.X ij.1 ⊓ qG.X ij.2)).property)
          (DCAG.SheafOfModules.LocalKernel.presentationOver (M := F) (homOfLE inf_le_left)
            (qF.presentation ij.1))
          (DCAG.SheafOfModules.LocalKernel.presentationOver (M := G) (homOfLE inf_le_right)
            (qG.presentation ij.2))).ofIsIso e.inv }
  exact qT.isQuasicoherent

end AlgebraicGeometry
