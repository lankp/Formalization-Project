/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/TensorPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower

/-!
# Integer tensor powers of an invertible sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.Invertible.structureSheafification`: the sheafification
  `DCAG.SheafOfModules.Tensor.sheafification`, the last factor of the sheaf tensor product, seen as
  a functor on presheaves of modules over the structure sheaf.
* `DCAG.SheafOfModules.Invertible.structureSheafificationAdjunction`: the sheafification adjunction
  of `structureSheafification`, with right adjoint the forgetful functor.
* `DCAG.SheafOfModules.Invertible.tensorProductBifunctor`: the tensor product bifunctor on sheaves
  of modules: tensor the underlying presheaves and sheafify.
* `DCAG.SheafOfModules.Invertible.tensorProduct`: the sheaf tensor product of two sheaves of
  modules, as a value of the bifunctor.
* `DCAG.SheafOfModules.Invertible.tensorProductIso`: the sheaf tensor bifunctor applied to a pair of
  isomorphisms.
* `DCAG.SheafOfModules.Invertible.tensorProductLeftUnitor`: the left unit constraint of the sheaf
  tensor product: sheafify the presheaf left unitor, then apply the sheafification counit.
* `DCAG.SheafOfModules.Invertible.tensorProductRightUnitor`: the right unit constraint of the sheaf
  tensor product.
* `DCAG.SheafOfModules.Invertible.tensorProductAssociator`: the associativity constraint of the
  sheaf tensor product.
* `DCAG.SheafOfModules.Invertible.tensorProductBraiding`: the symmetry constraint of the sheaf
  tensor product, obtained by sheafifying the presheaf braiding.

## Main results

* `DCAG.SheafOfModules.Invertible.isIso_structureSheafification_map_whiskerRight`: the form
  of `DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight`: if
  `structureSheafification` inverts `f`, it inverts `f ⊗ 𝟙 X`.
* `DCAG.SheafOfModules.Invertible.isIso_structureSheafification_map_whiskerLeft`: the case of
  `DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft`: if
  `structureSheafification` inverts `f`, it inverts `𝟙 X ⊗ f`.
* `AlgebraicGeometry.Scheme.isEquivalence_tensorRightFunctor`: tensoring on the right by an
  invertible sheaf of modules on a scheme is an equivalence.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open DCAG.SheafOfModules (IsInvertible)

attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf

universe v u w

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The sheafification `DCAG.SheafOfModules.Tensor.sheafification`, the last factor of the
sheaf tensor product, seen as a functor on presheaves of modules over the structure sheaf. -/
noncomputable abbrev structureSheafification :
    PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  DCAG.SheafOfModules.Tensor.sheafification
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩

/-- The sheafification adjunction of `structureSheafification`, with right adjoint the forgetful
functor. -/
noncomputable abbrev structureSheafificationAdjunction :
    structureSheafification O hO ⊣
      SheafOfModules.forget.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩

/-- The case of `DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight`:
if `structureSheafification` inverts `f`, it inverts `f ⊗ 𝟙 X`. -/
theorem isIso_structureSheafification_map_whiskerRight
    {A B : PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj} (f : A ⟶ B)
    (X : PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
    (hf : IsIso ((structureSheafification O hO).map f)) :
    IsIso ((structureSheafification O hO).map (PresheafOfModules.tensorHom f (𝟙 X))) :=
  (DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff
      (R := ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩) _).2
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight O hO f X
      ((DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff
        (R := ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩) f).1 hf))

/-- The case of `DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft`: if
`structureSheafification` inverts `f`, it inverts `𝟙 X ⊗ f`. -/
theorem isIso_structureSheafification_map_whiskerLeft
    (X : PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
    {A B : PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj} (f : A ⟶ B)
    (hf : IsIso ((structureSheafification O hO).map f)) :
    IsIso ((structureSheafification O hO).map (PresheafOfModules.tensorHom (𝟙 X) f)) :=
  (DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff
      (R := ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩) _).2
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft O hO X f
      ((DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff
        (R := ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩) f).1 hf))

/-- The tensor product bifunctor on sheaves of modules: tensor the underlying presheaves and
sheafify. -/
@[implicit_reducible]
noncomputable def tensorProductBifunctor :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ×
        SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) := by
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
        := by
    change MonoidalCategory
      (PresheafOfModules.{w} (ringPresheaf O))
    infer_instance
  exact Functor.prod
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ⋙
    tensor (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj) ⋙
    structureSheafification O hO

/-- The sheaf tensor product of two sheaves of modules, as a value of the bifunctor. -/
noncomputable abbrev tensorProduct
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :=
  (tensorProductBifunctor O hO).obj (M, N)

/-- The sheaf tensor bifunctor applied to a pair of isomorphisms. -/
noncomputable def tensorProductIso
    {M M' N N' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (e : M ≅ M') (f : N ≅ N') :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj (M)).obj
        (N)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (M')).obj (N')) :=
  (tensorProductBifunctor O hO).mapIso (Iso.prod e f)

/-- The left unit constraint of the sheaf tensor product: sheafify the presheaf left unitor, then
apply the sheafification counit. -/
noncomputable def tensorProductLeftUnitor
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        ((SheafOfModules.unit
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)))).obj (M)) ≅ M
        := by
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
        :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := O)
  exact (structureSheafification O hO).mapIso (λ_ M.val) ≪≫
    (asIso (structureSheafificationAdjunction O hO).counit).app M

/-- The right unit constraint of the sheaf tensor product. -/
noncomputable def tensorProductRightUnitor
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj (M)).obj
        ((SheafOfModules.unit
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)))) ≅ M :=
        by
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
        :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := O)
  exact (structureSheafification O hO).mapIso (ρ_ M.val) ≪≫
    (asIso (structureSheafificationAdjunction O hO).counit).app M

/-- The associativity constraint of the sheaf tensor product. -/
noncomputable def tensorProductAssociator
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
            (M)).obj (N))))).obj (P)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (M)).obj (((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
              (N)).obj (P))))) := by
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
        :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := O)
  letI : IsIso ((structureSheafification O hO).map
      ((structureSheafificationAdjunction O hO).unit.app (M.val ⊗ N.val) ▷ P.val)) :=
    isIso_structureSheafification_map_whiskerRight O hO _ P.val inferInstance
  letI : IsIso ((structureSheafification O hO).map
      (M.val ◁ (structureSheafificationAdjunction O hO).unit.app (N.val ⊗ P.val))) :=
    isIso_structureSheafification_map_whiskerLeft O hO M.val _ inferInstance
  exact ((asIso ((structureSheafification O hO).map
      ((structureSheafificationAdjunction O hO).unit.app (M.val ⊗ N.val) ▷ P.val))).symm ≪≫
    (structureSheafification O hO).mapIso (α_ M.val N.val P.val) ≪≫
      asIso ((structureSheafification O hO).map
        (M.val ◁ (structureSheafificationAdjunction O hO).unit.app (N.val ⊗ P.val))) :)

/-- The symmetry constraint of the sheaf tensor product, obtained by sheafifying the presheaf
braiding. -/
noncomputable def tensorProductBraiding
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj (M)).obj
        (N)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (N)).obj (M)) := by
  letI : MonoidalCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
        :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := O)
  letI : SymmetricCategory
      (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
        :=
    PresheafOfModulesOfCommRing.symmetricCategory (R := O)
  exact (structureSheafification O hO).mapIso (β_ M.val N.val)

end DCAG.SheafOfModules.Invertible

/-- Tensoring on the right by an invertible sheaf of modules on a scheme is an equivalence. -/
instance AlgebraicGeometry.Scheme.isEquivalence_tensorRightFunctor
    {X : AlgebraicGeometry.Scheme.{u}} (L : X.Modules)
    [IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.sheaf.property⟩).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf X.ringCatSheaf.2 L

/-- Tensoring on the right by an invertible sheaf of modules on a ringed space is an equivalence. -/
instance AlgebraicGeometry.RingedSpace.isEquivalence_tensorRightFunctor
    {X : AlgebraicGeometry.RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf
    (structureSheafRing X).property L

end
