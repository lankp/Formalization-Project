/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalInduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Transport
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The sheaf tensor product carries the symmetric monoidal structure of sheaves of modules

Let `O` be a sheaf of commutative rings on a site `(C, J)` with sheafification.
`library/Preliminaries/ModulesOnSites/Sheaf/Monoidal.lean` puts a symmetric monoidal structure
on `SheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)` by
localizing the monoidal structure of presheaves of modules along sheafification. Its tensor
product is isomorphic to the tensor product sheaf `DCAG.SheafOfModules.Tensor.sheafTensor`, by
`DCAG.SheafOfModules.tensorObjIso`, and its constraints are given by no formula.
`library/Preliminaries/SheavesOfModules/Divisors/TensorPower.lean` has explicit unit, associativity
and symmetry constraints `DCAG.SheafOfModules.Invertible.tensorProduct…` of
`DCAG.SheafOfModules.Tensor.sheafTensor`. This file proves that these are a symmetric monoidal
structure, the localized one transported along `tensorObjIso`.

This gives the pentagon and the hexagon for the explicit constraints, on which the multiplication of
tensor powers of an invertible sheaf and its coherence laws rest.

## Main definitions

* `DCAG.SheafOfModules.sheafTensorStruct`: the `MonoidalCategoryStruct` whose tensor product
  is `DCAG.SheafOfModules.Tensor.sheafTensor` and whose constraints are the explicit ones.
* `DCAG.SheafOfModules.sheafTensorMonoidal`: that struct is a monoidal category.
* `DCAG.SheafOfModules.sheafTensorSymmetric`: it is symmetric, with braiding the explicit
  symmetry constraint `Invertible.tensorProductBraiding`.

## Implementation notes

`Monoidal.induced` transports the axioms from the localized structure across `tensorObjIso`. It is
left to check that `tensorObjIso` carries each explicit constraint to the localized one:
`tensorObjIso_associativity`, `tensorObjIso_leftUnitor`, `tensorObjIso_rightUnitor` and
`tensorObjIso_braiding`. These come from the comparisons `associator_eq_tensorSheafAssociator`,
`leftUnitor_hom_eq`, `rightUnitor_hom_eq` and `braiding_hom_eq` of `TensorSheafCoherence`, whose
constraints are built with Mathlib's sheafification;
`tensorSheafAssociator_eq_tensorProductAssociator` and its companions pass to
`Invertible.structureSheafification`, with which the explicit constraints are built.

The canonical map `M ⊗ N ⟶ M ⊗_O N` is written `toSheafTensor` and not as the unit of
`Invertible.structureSheafificationAdjunction`, although the two are the same morphism. The target
of the first is written with `Tensor.sheafTensor`, that of the second with Mathlib's monoidal
structure on presheaves of modules, and Lean compares the two slowly on iterated tensor products.

`sheafTensorStruct` and `sheafTensorMonoidal` are `@[instance_reducible]` but not instances, like
`monoidalCategory`: a file that needs them says so with `attribute [local instance]`.

`sheafifyMonoidal` and `sheafifyBraided` say that sheafification is a monoidal and braided functor
for `monoidalCategory`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf

attribute [local instance_reducible] CategoryTheory.LocalizedMonoidal
  CategoryTheory.Localization.Monoidal.toMonoidalCategory

attribute [local implicit_reducible] MonoidalCategoryStruct.tensorObj
  ConcreteCategory.hom ConcreteCategory.ofHom HasForget₂.forget₂
  monoidalCategoryPresheafOfModules Tensor.sheafTensor
  TensorSheafification.sheafify _root_.PresheafOfModules.tensorObj
  _root_.PresheafOfModulesOfCommRing.Monoidal.tensorObj
  _root_.PresheafOfModulesOfCommRing.Monoidal.tensorObjMap
  _root_.PresheafOfModules.restrictₛₗ ModuleCat.tensorRestrictMap
  ModuleCat.MonoidalCategory.tensorLift ModuleCat.restrictScalars ModuleCat.RestrictScalars.obj'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory braidedCategory symmetricCategory

/-- The localized monoidal category of sheaves of modules. -/
abbrev SheafLocalizedMonoidal :=
  LocalizedMonoidal (sheafifyFunctor O hO) (localIso (J := J) O) (sheafifyUnitIso O hO)

/-- Sheafification is a monoidal functor for `monoidalCategory`. -/
@[instance_reducible]
noncomputable def sheafifyMonoidal : (sheafifyFunctor O hO).Monoidal :=
  show (Localization.Monoidal.toMonoidalCategory (sheafifyFunctor O hO)
    (localIso (J := J) O) (sheafifyUnitIso O hO)).Monoidal from inferInstance

attribute [local instance] sheafifyMonoidal

/-- Sheafification is a braided functor for `monoidalCategory` and `braidedCategory`. -/
@[instance_reducible]
noncomputable def sheafifyBraided : (sheafifyFunctor O hO).Braided :=
  show (Localization.Monoidal.toMonoidalCategory (sheafifyFunctor O hO)
    (localIso (J := J) O) (sheafifyUnitIso O hO)).Braided from inferInstance

attribute [local instance] sheafifyBraided

/-- The unit of sheafification is natural. -/
theorem toSheafifyVal_naturality
    {P Q : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj} (f : P ⟶ Q) :
    TensorSheafification.toSheafify O hO P ≫ ((sheafifyFunctor O hO).map f).val =
      f ≫ TensorSheafification.toSheafify O hO Q :=
  ((TensorSheafification.sheafifyAdjunction O hO).unit.naturality f).symm

/-- The tensor product of two morphisms of sheaves of modules. -/
noncomputable abbrev sheafifyTensorHom
    {M M' N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (Invertible.structureSheafification O hO).obj (M.val ⊗ N.val) ⟶
      (Invertible.structureSheafification O hO).obj (M'.val ⊗ N'.val) :=
  (Invertible.structureSheafification O hO).map (f.val ⊗ₘ g.val)

/-- The tensor product `M ⊗ g`. -/
noncomputable abbrev sheafifyWhiskerLeft
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    {N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (g : N ⟶ N') :
    (Invertible.structureSheafification O hO).obj (M.val ⊗ N.val) ⟶
      (Invertible.structureSheafification O hO).obj (M.val ⊗ N'.val) :=
  (Invertible.structureSheafification O hO).map (M.val ◁ g.val)

/-- The tensor product `f ⊗ N`. -/
noncomputable abbrev sheafifyWhiskerRight
    {M M' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (f : M ⟶ M')
    (N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.structureSheafification O hO).obj (M.val ⊗ N.val) ⟶
      (Invertible.structureSheafification O hO).obj (M'.val ⊗ N.val) :=
  (Invertible.structureSheafification O hO).map (f.val ▷ N.val)

/-- The isomorphism of the two tensor products is natural. -/
theorem tensorObjIso_naturality
    {M M' N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g) ≫ (tensorObjIso O hO M' N').hom =
      (tensorObjIso O hO M N).hom ≫ sheafifyTensorHom O hO f g :=
  (Iso.inv_comp_eq _).mp
    ((Strict.tensorHom_eq O hO f g).symm.trans (tensorHom_eq_sheafify_map O hO f g))

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The identification of the restriction of scalars along the identity with the forgetful
functor is the identity on each sheaf of modules. -/
private theorem forgetCompRestrictScalarsIdIso_inv_app (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (Tensor.ringSheaf R)) :
    (Tensor.forgetCompRestrictScalarsIdIso R).inv.app M = 𝟙 _ := by
  ext
  rfl

/-- The counit of `Tensor.sheafificationForgetAdjunction` is that of
`Tensor.sheafificationAdjunction`. -/
theorem sheafificationForgetAdjunction_counit_app (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (Tensor.ringSheaf R)) :
    (Tensor.sheafificationForgetAdjunction R).counit.app M =
      (Tensor.sheafificationAdjunction R).counit.app M := by
  rw [← Adjunction.homEquiv_symm_id, Tensor.sheafificationForgetAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_symm_apply, Category.id_comp,
    forgetCompRestrictScalarsIdIso_inv_app]
  exact (Tensor.sheafificationAdjunction R).homEquiv_symm_id M

/-- The left unit constraint `tensorSheafLeftUnitor` of `TensorSheafCoherence` is the fixed one,
`Invertible.tensorProductLeftUnitor`. -/
theorem tensorSheafLeftUnitor_eq_tensorProductLeftUnitor
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    tensorSheafLeftUnitor O hO M = Invertible.tensorProductLeftUnitor O hO M :=
  Iso.ext (congrArg (_ ≫ ·) (sheafificationForgetAdjunction_counit_app
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ M).symm)

/-- The right unit constraint `tensorLeftFunctorObjUnitIso` is the fixed one,
`Invertible.tensorProductRightUnitor`. -/
theorem tensorLeftFunctorObjUnitIso_eq_tensorProductRightUnitor
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    tensorLeftFunctorObjUnitIso O hO M = Invertible.tensorProductRightUnitor O hO M :=
  Iso.ext (congrArg (_ ≫ ·) (sheafificationForgetAdjunction_counit_app
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ M).symm)

/-- The comparison `tensorSheafAssocLeft`, with Mathlib's sheafification moved past the
comparison `sheafifyIsoSheafification` to the sealed one. -/
theorem tensorSheafAssocLeft_hom_eq
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (tensorSheafAssocLeft O hO M N P).hom =
      (sheafifyIsoSheafification O hO).hom.app ((M.val ⊗ N.val) ⊗ P.val) ≫
        (Invertible.structureSheafification O hO).map (toSheafTensor O hO M N ▷ P.val) :=
  (sheafifyIsoSheafification O hO).hom.naturality _

/-- The comparison `tensorSheafAssocRight`, with Mathlib's sheafification moved past the
comparison `sheafifyIsoSheafification` to the sealed one. -/
theorem tensorSheafAssocRight_hom_eq
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (tensorSheafAssocRight O hO M N P).hom =
      (sheafifyIsoSheafification O hO).hom.app (M.val ⊗ N.val ⊗ P.val) ≫
        (Invertible.structureSheafification O hO).map (M.val ◁ toSheafTensor O hO N P) :=
  (sheafifyIsoSheafification O hO).hom.naturality _

section TensorProductAssociator

/-- The sealed sheafification inverts `toSheafTensor`, the unit of
`Invertible.structureSheafificationAdjunction`. -/
private theorem isIso_structureSheafification_map_toSheafTensor
    (M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    IsIso ((Invertible.structureSheafification O hO).map (toSheafTensor O hO M N)) :=
  inferInstanceAs (IsIso ((Invertible.structureSheafification O hO).map
    ((Invertible.structureSheafificationAdjunction O hO).unit.app (M.val ⊗ N.val))))

/-- The sealed sheafification inverts `toSheafTensor M N ▷ P`. -/
private theorem isIso_structureSheafification_map_toSheafTensor_whiskerRight
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    IsIso ((Invertible.structureSheafification O hO).map (toSheafTensor O hO M N ▷ P.val)) :=
  Invertible.isIso_structureSheafification_map_whiskerRight O hO _ P.val
    (isIso_structureSheafification_map_toSheafTensor O hO M N)

/-- The sealed sheafification inverts `M ◁ toSheafTensor N P`. -/
private theorem isIso_structureSheafification_map_whiskerLeft_toSheafTensor
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    IsIso ((Invertible.structureSheafification O hO).map (M.val ◁ toSheafTensor O hO N P)) :=
  Invertible.isIso_structureSheafification_map_whiskerLeft O hO M.val _
    (isIso_structureSheafification_map_toSheafTensor O hO N P)

attribute [local instance] isIso_structureSheafification_map_toSheafTensor_whiskerRight
  isIso_structureSheafification_map_whiskerLeft_toSheafTensor

/-- The associator in terms of the morphisms from the presheaf tensor product. -/
private theorem tensorProductAssociator_eq_toSheafTensor
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    Invertible.tensorProductAssociator O hO M N P =
      (asIso ((Invertible.structureSheafification O hO).map
          (toSheafTensor O hO M N ▷ P.val))).symm ≪≫
        (Invertible.structureSheafification O hO).mapIso (α_ M.val N.val P.val) ≪≫
          asIso ((Invertible.structureSheafification O hO).map
            (M.val ◁ toSheafTensor O hO N P)) :=
  rfl

/-- The associator on the sheafification of `(M ⊗ N) ⊗ P` is that of presheaves. -/
theorem map_toSheafTensor_whiskerRight_comp_tensorProductAssociator_hom
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.structureSheafification O hO).map (toSheafTensor O hO M N ▷ P.val) ≫
        (Invertible.tensorProductAssociator O hO M N P).hom =
      (Invertible.structureSheafification O hO).map (α_ M.val N.val P.val).hom ≫
        (Invertible.structureSheafification O hO).map (M.val ◁ toSheafTensor O hO N P) := by
  rw [tensorProductAssociator_eq_toSheafTensor]
  exact Iso.hom_inv_id_assoc (asIso _) _

end TensorProductAssociator

/-- The associators of the two tensor products agree. -/
theorem tensorSheafAssocLeft_hom_comp_tensorProductAssociator_hom
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (tensorSheafAssocLeft O hO M N P).hom ≫ (Invertible.tensorProductAssociator O hO M N P).hom =
      (sheafifyIsoSheafification O hO).hom.app ((M.val ⊗ N.val) ⊗ P.val) ≫
        (Invertible.structureSheafification O hO).map (α_ M.val N.val P.val).hom ≫
          (Invertible.structureSheafification O hO).map (M.val ◁ toSheafTensor O hO N P) :=
  (congrArg (· ≫ _) (tensorSheafAssocLeft_hom_eq O hO M N P)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (map_toSheafTensor_whiskerRight_comp_tensorProductAssociator_hom O hO M N P)))

/-- The associativity constraint `tensorSheafAssociator` of `TensorSheafCoherence`, built with
Mathlib's sheafification, is the fixed one, `Invertible.tensorProductAssociator`, built with the
sealed one. -/
theorem tensorSheafAssociator_eq_tensorProductAssociator
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    tensorSheafAssociator O hO M N P = Invertible.tensorProductAssociator O hO M N P :=
  Iso.ext ((Iso.inv_comp_eq (tensorSheafAssocLeft O hO M N P)).mpr
    ((congrArg (_ ≫ ·) (tensorSheafAssocRight_hom_eq O hO M N P)).trans
      (((sheafifyIsoSheafification O hO).hom.naturality_assoc _ _).trans
        (tensorSheafAssocLeft_hom_comp_tensorProductAssociator_hom O hO M N P).symm)))

private theorem tensorObjIso_associativity_aux {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {O : Cᵒᵖ ⥤ CommRingCat} (hO : Presheaf.IsSheaf J (ringPresheaf O))
    [J.WEqualsLocallyBijective AddCommGrpCat] [HasWeakSheafify J AddCommGrpCat]
    {M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} :
    let leftComparison := (tensorObjIso O hO M N ⊗ᵢ Iso.refl P) ≪≫
      tensorObjIso O hO
        (((Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
            hO⟩).obj M).obj N) P
    let rightComparison := (Iso.refl M ⊗ᵢ tensorObjIso O hO N P) ≪≫
      tensorObjIso O hO M
        (((Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj P)
    leftComparison.hom ≫ (Invertible.tensorProductAssociator O hO M N P).hom =
      (α_ M N P).hom ≫ rightComparison.hom →
    (tensorObjIso O hO M N).hom ▷ P ≫
        (tensorObjIso O hO
              (((Tensor.sheafTensor
                        { obj := O,
                          property :=
                            Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat)
                              hO }).obj
                    M).obj
                N)
              P).hom ≫
          (Invertible.tensorProductAssociator O hO M N P).hom =
      (α_ M N P).hom ≫
        M ◁ (tensorObjIso O hO N P).hom ≫
          (tensorObjIso O hO M
              (((Tensor.sheafTensor
                        { obj := O,
                          property :=
                            Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat)
                              hO }).obj
                    N).obj
                P)).hom := by
  intro leftComparison rightComparison coherence
  have leftHom : leftComparison.hom = (tensorObjIso O hO M N).hom ▷ P ≫
      (tensorObjIso O hO
        (((Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj N)
        P).hom :=
    congrArg (· ≫ _) (@MonoidalCategory.tensorHom_id _ _ (monoidalCategory O hO)
      _ _ (tensorObjIso O hO M N).hom P)
  have rightHom : rightComparison.hom = M ◁ (tensorObjIso O hO N P).hom ≫
      (tensorObjIso O hO M
        (((Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj
          P)).hom :=
    congrArg (· ≫ _) (@MonoidalCategory.id_tensorHom _ _ (monoidalCategory O hO)
      M _ _ (tensorObjIso O hO N P).hom)
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (Invertible.tensorProductAssociator O hO M N P).hom) leftHom).symm.trans
      coherence)).trans (congrArg ((α_ M N P).hom ≫ ·) rightHom)

/-- The comparison carries the localized associator to the fixed associativity constraint of the
sheaf tensor product. -/
theorem tensorObjIso_associativity
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (tensorObjIso O hO M N).hom ▷ P ≫
      (tensorObjIso O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (M)).obj (N))) P).hom ≫
      (Invertible.tensorProductAssociator O hO M N P).hom =
    (α_ M N P).hom ≫ M ◁ (tensorObjIso O hO N P).hom ≫
      (tensorObjIso O hO M ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (N)).obj (P)))).hom := by
  let leftComparison := (tensorObjIso O hO M N ⊗ᵢ Iso.refl P) ≪≫
    tensorObjIso O hO
      (((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj N) P
  let rightComparison := (Iso.refl M ⊗ᵢ tensorObjIso O hO N P) ≪≫
    tensorObjIso O hO M
      (((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj P)
  have constraintHom : leftComparison.inv ≫ (α_ M N P).hom ≫ rightComparison.hom =
      (Invertible.tensorProductAssociator O hO M N P).hom :=
    congrArg Iso.hom (((Strict.associator_eq O hO M N P).symm.trans
      (associator_eq_tensorSheafAssociator O hO M N P)).trans
        (tensorSheafAssociator_eq_tensorProductAssociator O hO M N P))
  have coherence := ((Iso.inv_comp_eq leftComparison).mp constraintHom).symm
  exact tensorObjIso_associativity_aux hO coherence

/-- The comparison carries the localized left unitor to the fixed left unit constraint. -/
theorem tensorObjIso_leftUnitor
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (tensorObjIso O hO (SheafOfModules.unit _) M).hom ≫
      (Invertible.tensorProductLeftUnitor O hO M).hom = (λ_ M).hom := by
  rw [← tensorSheafLeftUnitor_eq_tensorProductLeftUnitor]
  exact (leftUnitor_hom_eq O hO M).symm

/-- The comparison carries the localized right unitor to the fixed right unit constraint. -/
theorem tensorObjIso_rightUnitor
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (tensorObjIso O hO M (SheafOfModules.unit _)).hom ≫
      (Invertible.tensorProductRightUnitor O hO M).hom = (ρ_ M).hom := by
  rw [← tensorLeftFunctorObjUnitIso_eq_tensorProductRightUnitor]
  exact (rightUnitor_hom_eq O hO M).symm

/-- The comparison carries the localized braiding to the fixed symmetry constraint. -/
theorem tensorObjIso_braiding
    (M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (tensorObjIso O hO M N).hom ≫ (Invertible.tensorProductBraiding O hO M N).hom =
      (β_ M N).hom ≫ (tensorObjIso O hO N M).hom :=
  (braiding_hom_eq O hO M N).symm

/-- The identity, as a functor to the localized monoidal category. -/
noncomputable def toSheafLocalized :
    SheafOfModules.{w} (TensorSheafification.structureSheaf O hO) ⥤ SheafLocalizedMonoidal O hO :=
  𝟭 _

/-- The functor `toSheafLocalized` is faithful. -/
instance toSheafLocalizedFaithful : (toSheafLocalized O hO).Faithful where
  map_injective h := h

/-- The fixed associativity constraint, in the form in which
`CategoryTheory.Monoidal.InducingFunctorData` asks for it: conjugating the localized associator
by the comparison isomorphism gives it back. -/
theorem tensorProductAssociator_eq_comparison
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductAssociator O hO M N P).hom =
      (((tensorObjIso O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (M)).obj (N))) P).symm ≪≫
            ((tensorObjIso O hO M N).symm ⊗ᵢ Iso.refl P)) ≪≫
          α_ M N P ≪≫
          ((Iso.refl M ⊗ᵢ tensorObjIso O hO N P) ≪≫
            tensorObjIso O hO M ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (N)).obj (P))))).hom := by
  refine ((Iso.eq_inv_comp (whiskerRightIso (tensorObjIso O hO M N) P ≪≫
      tensorObjIso O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          M).obj N)) P)).mpr
    ((Category.assoc _ _ _).trans (tensorObjIso_associativity O hO M N P))).trans ?_
  change ((tensorObjIso O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          M).obj N)) P).inv ≫ (tensorObjIso O hO M N).inv ▷ P) ≫
      (α_ M N P).hom ≫ M ◁ (tensorObjIso O hO N P).hom ≫
        (tensorObjIso O hO M ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
            N).obj P))).hom =
    ((tensorObjIso O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          M).obj N)) P).inv ≫ ((tensorObjIso O hO M N).inv ⊗ₘ 𝟙 P)) ≫
      (α_ M N P).hom ≫ (𝟙 M ⊗ₘ (tensorObjIso O hO N P).hom) ≫
        (tensorObjIso O hO M ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
            N).obj P))).hom
  rw [tensorHom_id (tensorObjIso O hO M N).inv P, id_tensorHom M (tensorObjIso O hO N P).hom]

/-- The fixed left unit constraint, in the form `CategoryTheory.Monoidal.InducingFunctorData`
asks for it. -/
theorem tensorProductLeftUnitor_eq_comparison
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductLeftUnitor O hO M).hom =
      (((tensorObjIso O hO (SheafOfModules.unit _) M).symm ≪≫
          ((Iso.refl (SheafOfModules.unit (TensorSheafification.structureSheaf O hO))).symm ⊗ᵢ
            Iso.refl M)) ≪≫ λ_ M).hom := by
  refine ((Iso.eq_inv_comp (tensorObjIso O hO (SheafOfModules.unit _) M)).mpr
    (tensorObjIso_leftUnitor O hO M)).trans ?_
  change _ = ((tensorObjIso O hO (SheafOfModules.unit _) M).inv ≫
    (𝟙 (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)) ⊗ₘ 𝟙 M)) ≫ (λ_ M).hom
  rw [id_tensorHom_id, Category.comp_id (tensorObjIso O hO (SheafOfModules.unit _) M).inv]

/-- The fixed right unit constraint, in the form `CategoryTheory.Monoidal.InducingFunctorData`
asks for it. -/
theorem tensorProductRightUnitor_eq_comparison
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductRightUnitor O hO M).hom =
      (((tensorObjIso O hO M (SheafOfModules.unit _)).symm ≪≫
          (Iso.refl M ⊗ᵢ
            (Iso.refl (SheafOfModules.unit (TensorSheafification.structureSheaf O hO))).symm)) ≪≫
        ρ_ M).hom := by
  refine ((Iso.eq_inv_comp (tensorObjIso O hO M (SheafOfModules.unit _))).mpr
    (tensorObjIso_rightUnitor O hO M)).trans ?_
  change _ = ((tensorObjIso O hO M (SheafOfModules.unit _)).inv ≫
    (𝟙 M ⊗ₘ 𝟙 (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)))) ≫ (ρ_ M).hom
  rw [id_tensorHom_id, Category.comp_id (tensorObjIso O hO M (SheafOfModules.unit _)).inv]

/-- Whiskering on the left for the sheaf tensor product, conjugated into the localized monoidal
structure by the comparison isomorphism. -/
theorem sheafifyWhiskerLeft_eq_comparison
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    {N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (g : N ⟶ N') :
    sheafifyWhiskerLeft O hO M g =
      (tensorObjIso O hO M N).inv ≫ M ◁ g ≫ (tensorObjIso O hO M N').hom := by
  refine (Iso.eq_inv_comp (tensorObjIso O hO M N)).mpr ?_
  rw [← MonoidalCategory.id_tensorHom M g]
  exact (tensorObjIso_naturality O hO (𝟙 M) g).symm

/-- Whiskering on the right for the sheaf tensor product, conjugated into the localized monoidal
structure by the comparison isomorphism. -/
theorem sheafifyWhiskerRight_eq_comparison
    {M M' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (f : M ⟶ M')
    (N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    sheafifyWhiskerRight O hO f N =
      (tensorObjIso O hO M N).inv ≫ f ▷ N ≫ (tensorObjIso O hO M' N).hom := by
  refine (Iso.eq_inv_comp (tensorObjIso O hO M N)).mpr ?_
  rw [← MonoidalCategory.tensorHom_id f N]
  exact (tensorObjIso_naturality O hO f (𝟙 N)).symm

/-- The sheaf tensor product of a pair of morphisms, conjugated into the localized monoidal
structure by the comparison isomorphism. -/
theorem sheafifyTensorHom_eq_comparison
    {M M' N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)}
    (f : M ⟶ M') (g : N ⟶ N') :
    sheafifyTensorHom O hO f g =
      (tensorObjIso O hO M N).inv ≫ (f ⊗ₘ g) ≫ (tensorObjIso O hO M' N').hom :=
  (Iso.eq_inv_comp (tensorObjIso O hO M N)).mpr (tensorObjIso_naturality O hO f g).symm

/-- The tensor product, unit, associator and unitors of sheaves of modules. -/
@[instance_reducible]
noncomputable def sheafTensorStruct :
    MonoidalCategoryStruct (SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) where
  tensorObj M N := (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj (M)).obj (N))
  tensorHom f g := sheafifyTensorHom O hO f g
  whiskerLeft M _ _ g := sheafifyWhiskerLeft O hO M g
  whiskerRight f N := sheafifyWhiskerRight O hO f N
  tensorUnit := SheafOfModules.unit _
  leftUnitor := Invertible.tensorProductLeftUnitor O hO
  rightUnitor := Invertible.tensorProductRightUnitor O hO
  associator := Invertible.tensorProductAssociator O hO

/-- The identity functor from `sheafTensorStruct` to the localized monoidal structure is an
inducing functor: the comparison `tensorObjIso` is monoidal for the fixed constraints. -/
noncomputable def sheafTensorInducingData :
    letI := sheafTensorStruct O hO
    Monoidal.InducingFunctorData (toSheafLocalized O hO) :=
  letI := sheafTensorStruct O hO
  { μIso := tensorObjIso O hO
    εIso := Iso.refl _
    whiskerLeft_eq := fun M _ _ g ↦ sheafifyWhiskerLeft_eq_comparison O hO M g
    whiskerRight_eq := fun f N ↦ sheafifyWhiskerRight_eq_comparison O hO f N
    tensorHom_eq := fun f g ↦ sheafifyTensorHom_eq_comparison O hO f g
    associator_eq := fun M N P ↦ tensorProductAssociator_eq_comparison O hO M N P
    leftUnitor_eq := fun M ↦ tensorProductLeftUnitor_eq_comparison O hO M
    rightUnitor_eq := fun M ↦ tensorProductRightUnitor_eq_comparison O hO M }

/-- The monoidal structure on sheaves of modules. -/
@[instance_reducible]
noncomputable def sheafTensorMonoidal :
    MonoidalCategory (SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :=
  letI := sheafTensorStruct O hO
  Monoidal.induced (toSheafLocalized O hO) (sheafTensorInducingData O hO)

/-- The monoidal structure on sheaves of modules is symmetric. -/
@[instance_reducible]
noncomputable def sheafTensorSymmetric :
    letI := sheafTensorMonoidal O hO
    SymmetricCategory (SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :=
  letI := sheafTensorStruct O hO
  letI := sheafTensorMonoidal O hO
  letI : (toSheafLocalized O hO).Monoidal :=
    Monoidal.fromInducedMonoidal (toSheafLocalized O hO) (sheafTensorInducingData O hO)
  letI : BraidedCategory (SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :=
    BraidedCategory.ofFaithful (toSheafLocalized O hO) (Invertible.tensorProductBraiding O hO)
      fun M N ↦ tensorObjIso_braiding O hO M N
  letI : (toSheafLocalized O hO).Braided :=
    { braided := fun M N ↦ tensorObjIso_braiding O hO M N }
  SymmetricCategory.ofFaithful (toSheafLocalized O hO)

end DCAG.SheafOfModules
