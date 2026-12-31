/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Invertible sheaves of modules and dual pairings

## Main definitions

* `DCAG.SheafOfModules.IsTrivial`: a sheaf of `O`-modules is *trivial* when it is isomorphic, as an
  `O`-module, to `O` itself.
* `DCAG.SheafOfModules.braidingVal`: the braiding of the underlying presheaves of two sheaves of
  `O`-modules.
* `DCAG.SheafOfModules.forgetSheafifyIso`: sheafifying the underlying presheaf of a sheaf of modules
  recovers it: the counit of the sheafification adjunction is an isomorphism.
* `DCAG.SheafOfModules.tensorLeftSheafifyFunctorMapIso`: a morphism of presheaves of modules which
  sheafification inverts induces an isomorphism of the sheafified tensor functors.
* `DCAG.SheafOfModules.tensorLeftSheafifyFunctorUnitIso`: tensoring by the unit presheaf and
  sheafifying is the identity functor: the left unitor identifies the presheaf tensor product with
  the underlying presheaf, and sheafifying that returns the sheaf.
* `DCAG.SheafOfModules.tensorLeftFunctorUnitIso`: tensoring with the structure sheaf is the identity
  functor.
* `DCAG.SheafOfModules.tensorLeftFunctorIsoTensorLeftSheafifyFunctor`: the tensor functor
  `(DCAG.SheafOfModules.Tensor.sheafTensor _).obj L` of a sheaf of modules is the sheafified tensor
  functor of its underlying presheaf.
* `DCAG.SheafOfModules.tensorLeftFunctorEquivalenceOfPairing`: morphisms `N ⊗ L ⟶ O` and `L ⊗ N ⟶ O`
  of presheaves of modules which sheafification inverts make tensoring by `L` an equivalence, with
  quasi-inverse tensoring by `N`.

## Main results

* `DCAG.SheafOfModules.isIso_sheafify_map_comp`: sheafification inverts a composite as soon as it
  inverts both factors.
* `DCAG.SheafOfModules.isInvertible_of_pairing`: a sheaf of modules carrying a dual pairing is
  invertible.
* `DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit`: a sheaf of modules `L` is
  invertible if and only if `L ⊗ N ≅ O` for some `N`.
* `DCAG.SheafOfModules.isInvertible_of_tensor_iso_unit`: a sheaf of modules with a tensor inverse is
  invertible.
* `DCAG.SheafOfModules.isInvertible_of_tensor_isInvertible`: a tensor factor of an invertible sheaf
  of modules is invertible.
* `DCAG.SheafOfModules.isInvertible_of_isTrivial`: a trivial sheaf of modules is invertible.
* `DCAG.SheafOfModules.isInvertible_unit`: the structure sheaf, viewed as a module over itself, is
  invertible.

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] monoidalCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))

/-- A sheaf of `O`-modules is *trivial* when it is isomorphic, as an `O`-module, to `O` itself. -/
@[stacks 01CS "trivial"]
abbrev IsTrivial (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
  O hO)) : Prop :=
  Nonempty (L ≅ SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
    hO))

attribute [local instance] symmetricCategoryPresheafOfModules

/-- The braiding of the underlying presheaves of two sheaves of `O`-modules. -/
noncomputable def braidingVal (L N : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    N.val ⊗ L.val ≅ L.val ⊗ N.val :=
  β_ N.val L.val

section Sheafification

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Sheafifying the underlying presheaf of a sheaf of modules recovers it: the counit of the
sheafification adjunction is an isomorphism. -/
noncomputable def forgetSheafifyIso :
    SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
      DCAG.SheafOfModules.TensorSheafification.sheafify O hO ≅ 𝟭 _ := by
  have h : ((SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)
    ⋙
        PresheafOfModules.restrictScalars (𝟙
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)) ⋙
      PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.TensorSheafification.structureSheaf
        O hO).obj)) ≅ 𝟭 _ :=
    asIso (PresheafOfModules.sheafificationAdjunction
      (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) (𝟙 _)).counit
  exact h

/-- Sheafification inverts a composite as soon as it inverts both factors. -/
theorem isIso_sheafify_map_comp
    {A B D : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj} (f : A ⟶ B) (g : B ⟶ D)
    (hf : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map f))
    (hg : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map g)) :
    IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (f ≫ g)) := by
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

/-- Sheafification inverts the underlying presheaf morphism of an isomorphism of sheaves. -/
private theorem isIso_sheafify_map_forget_map_hom
    {L N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (e : L ≅ N) :
    IsIso ((TensorSheafification.sheafify O hO).map
      ((SheafOfModules.forget (TensorSheafification.structureSheaf O hO)).map e.hom)) :=
  ((TensorSheafification.sheafify O hO).mapIso
    ((SheafOfModules.forget (TensorSheafification.structureSheaf O hO)).mapIso e)).isIso_hom

/-- A morphism of presheaves of modules which sheafification inverts induces an isomorphism of the
sheafified tensor functors. -/
noncomputable def tensorLeftSheafifyFunctorMapIso
    {A B : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj} (f : A ⟶ B)
    (hf : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map f)) :
    (SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj A ⋙
      TensorSheafification.sheafify O hO) ≅
    (SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj B ⋙
      TensorSheafification.sheafify O hO) :=
  let β := tensorLeftSheafifyFunctorMap O hO f
  have h : ∀ F, IsIso (β.app F) := fun F ↦
    DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight O hO f F.val hf
  NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ (β.app F) (h F)) fun g ↦ β.naturality g

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The left unitor of presheaves of modules is natural. -/
private theorem tensorHom_id_comp_leftUnitor_hom
    {M N : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj} (f : M ⟶ N) :
    PresheafOfModules.tensorHom (O := O)
        (𝟙 (𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj))) f ≫
      (λ_ N).hom = (λ_ M).hom ≫ f := by
  apply PresheafOfModules.tensorObj_hom_ext
  intro openSet ringSection moduleSection
  let : Module (O.obj openSet) (M.obj openSet) := (M.obj openSet).isModule
  let : Module (O.obj openSet) (N.obj openSet) := (N.obj openSet).isModule
  change (λ_ N).hom.app openSet
      ((PresheafOfModules.tensorHom (𝟙 _) f).app openSet
        (ringSection ⊗ₜ moduleSection)) =
    f.app openSet ((λ_ M).hom.app openSet
      (ringSection ⊗ₜ moduleSection))
  refine (congrArg ((λ_ N).hom.app openSet)
    (PresheafOfModules.tensorHom_tmul (O := O)
      (𝟙 (𝟙_ (PresheafOfModules.{w}
        (TensorSheafification.structureSheaf O hO).obj))) f openSet
      ringSection moduleSection)).trans ?_
  change (ModuleCat.Hom.hom (R := O.obj openSet)
      (leftUnitor (C := ModuleCat.{w} (O.obj openSet)) (N.obj openSet)).hom)
      (ringSection ⊗ₜ[O.obj openSet] f.app openSet moduleSection) =
    f.app openSet ((ModuleCat.Hom.hom (R := O.obj openSet)
      (leftUnitor (C := ModuleCat.{w} (O.obj openSet)) (M.obj openSet)).hom)
        (ringSection ⊗ₜ[O.obj openSet] moduleSection))
  exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (R := O.obj openSet) _ _).trans
    (((f.app openSet).hom.map_smul ringSection moduleSection).symm.trans
      (congrArg (f.app openSet)
        (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (R := O.obj openSet)
          ringSection moduleSection)).symm)

/-- Tensoring by the unit presheaf and sheafifying is the identity functor: the left unitor
identifies the presheaf tensor product with the underlying presheaf, and sheafifying that returns
the sheaf. -/
noncomputable def tensorLeftSheafifyFunctorUnitIso :
    (SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj
        (𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)) ⋙
      TensorSheafification.sheafify O hO) ≅ 𝟭 _ :=
  Functor.isoWhiskerRight
      (NatIso.ofComponents
        (F := SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
          (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj
            (𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)))
        (G := SheafOfModules.forget (TensorSheafification.structureSheaf O hO))
        (fun moduleSheaf ↦ by
          change PresheafOfModules.tensorObj (O := O)
            (𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj))
              moduleSheaf.val ≅ moduleSheaf.val
          exact λ_ moduleSheaf.val)
        (fun {source target} morphism ↦ by
          exact tensorHom_id_comp_leftUnitor_hom O hO morphism.val))
      (TensorSheafification.sheafify O hO) ≪≫
    forgetSheafifyIso O hO

/-- Tensoring with the structure sheaf is the identity functor. -/
noncomputable def tensorLeftFunctorUnitIso :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
      (SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ≅ 𝟭 _ := by
  refine Iso.trans ?_ (asIso (DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).counit)
  exact Functor.isoWhiskerLeft (SheafOfModules.forget
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (Functor.isoWhiskerRight
      (leftUnitorNatIso (PresheafOfModules.{w}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj))
      (DCAG.SheafOfModules.Tensor.sheafification
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩))

/-- The tensor functor `(DCAG.SheafOfModules.Tensor.sheafTensor _).obj L` of a sheaf of modules is
the sheafified tensor functor of its underlying presheaf. -/
noncomputable def tensorLeftFunctorIsoTensorLeftSheafifyFunctor
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L ≅
      SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj L.val ⋙
        TensorSheafification.sheafify O hO :=
  Functor.isoWhiskerLeft
    (SheafOfModules.forget (TensorSheafification.structureSheaf O hO) ⋙
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O).obj L.val)
    (Tensor.sheafificationIso
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).symm

variable {O hO}

/-- Morphisms `N ⊗ L ⟶ O` and `L ⊗ N ⟶ O` of presheaves of modules which sheafification inverts make
tensoring by `L` an equivalence, with quasi-inverse tensoring by `N`. -/
noncomputable def tensorLeftFunctorEquivalenceOfPairing
    (L N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (ev : N.val ⊗ L.val ⟶ 𝟙_ _) (ev' : L.val ⊗ N.val ⟶ 𝟙_ _)
    (hev : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map ev))
    (hev' : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map ev')) :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ≌
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  .mk ((Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L)
    ((Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N)
    (NatIso.hcomp (tensorLeftFunctorIsoTensorLeftSheafifyFunctor O hO L)
        (tensorLeftFunctorIsoTensorLeftSheafifyFunctor O hO N) ≪≫
      (tensorLeftSheafifyFunctorTensorIso O hO N.val L.val).symm ≪≫
      tensorLeftSheafifyFunctorMapIso O hO ev hev ≪≫
        tensorLeftSheafifyFunctorUnitIso O hO).symm
    (NatIso.hcomp (tensorLeftFunctorIsoTensorLeftSheafifyFunctor O hO N)
        (tensorLeftFunctorIsoTensorLeftSheafifyFunctor O hO L) ≪≫
      (tensorLeftSheafifyFunctorTensorIso O hO L.val N.val).symm ≪≫
      tensorLeftSheafifyFunctorMapIso O hO ev' hev' ≪≫
        tensorLeftSheafifyFunctorUnitIso O hO)

/-- A sheaf of modules carrying a dual pairing is invertible. -/
theorem isInvertible_of_pairing
    (L N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (ev : N.val ⊗ L.val ⟶ 𝟙_ _) (ev' : L.val ⊗ N.val ⟶ 𝟙_ _)
    (hev : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map ev))
    (hev' : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map ev')) :
    IsInvertible O hO L :=
  (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO L).mpr
    (tensorLeftFunctorEquivalenceOfPairing L N ev ev' hev hev').isEquivalence_functor

/-- A sheaf of modules `L` is invertible if and only if `L ⊗ N ≅ O` for some `N`. -/
@[stacks 0B8K "(1) ⟺ (2)", stacks 0B8N "(1) ⟺ (2)"]
theorem isInvertible_iff_exists_tensor_iso_unit
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    IsInvertible O hO L ↔ ∃ N : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO),
      Nonempty (((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L).obj N ≅
        SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) := by
  constructor
  · rintro ⟨F, hF, ⟨a⟩⟩
    let := hF
    refine ⟨F.inv.obj (SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)), ⟨?_⟩⟩
    exact ((a.uniqueIso (tensorLeftFunctorUniversal O hO L)).symm.app _) ≪≫
      F.asEquivalence.counitIso.app (SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  · rintro ⟨N, ⟨e⟩⟩
    have h1 : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map
        ((Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
            (L.val ⊗ N.val))) :=
      (NatIso.isIso_map_iff (Tensor.sheafificationIso
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩) _).mpr
        inferInstance
    have h2 : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map
        ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map e.hom)) :=
      ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).mapIso
        ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 _)).mapIso e)).isIso_hom
    have h3 := isIso_sheafify_map_comp O hO _ _ h1 h2
    have h4 : IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (braidingVal O
      hO L N).hom) := inferInstance
    exact isInvertible_of_pairing L N _ _ (isIso_sheafify_map_comp O hO _ _ h4 h3) h3

variable (O hO) in
/-- A sheaf of modules with a tensor inverse is invertible. -/
theorem isInvertible_of_tensor_iso_unit
    {L N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (e : ((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L).obj N ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    IsInvertible O hO L :=
  (isInvertible_iff_exists_tensor_iso_unit L).mpr ⟨N, ⟨e⟩⟩

variable (O hO) in
/-- A tensor factor of an invertible sheaf of modules is invertible. -/
theorem isInvertible_of_tensor_isInvertible
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (h : IsInvertible O hO (((Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj N)) :
    IsInvertible O hO M := by
  obtain ⟨P, ⟨f⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit _).mp h
  exact isInvertible_of_tensor_iso_unit O hO (((tensorLeftFunctorObjIso O hO M N).app P).symm ≪≫ f)

end Sheafification

section Trivial

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

variable {O hO}

/-- A trivial sheaf of modules is invertible. -/
theorem isInvertible_of_isTrivial
    {L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)} (hL :
      IsTrivial O hO L) :
    IsInvertible O hO L := by
  refine (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO L).mpr ?_
  refine (Functor.isEquivalence_iff_of_iso (tensorLeftFunctorIsoTensorLeftSheafifyFunctor O hO L ≪≫
    tensorLeftSheafifyFunctorMapIso O hO
      ((SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).map
        hL.some.hom)
      (isIso_sheafify_map_forget_map_hom O hO hL.some) ≪≫
        tensorLeftSheafifyFunctorUnitIso O hO).symm).mp ?_
  exact Functor.isEquivalence_refl

variable (O hO)

/-- The structure sheaf, viewed as a module over itself, is invertible. -/
instance isInvertible_unit :
    IsInvertible O hO (SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :=
  isInvertible_of_isTrivial ⟨Iso.refl _⟩

end Trivial

end DCAG.SheafOfModules

end
