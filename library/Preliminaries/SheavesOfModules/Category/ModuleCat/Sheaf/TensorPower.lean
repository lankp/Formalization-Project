/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Separation.IsolatedPoint
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.Categories.Pullback
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
public import Mathlib.RingTheory.Smooth.Quotient
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Data.List.Indexes
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Presentation.Tensor
public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Preliminaries.Tags.StacksAttribute

/-!
# Integer tensor powers of an invertible sheaf of modules

## Main definitions

* `DCAG.Equivalence.powNatSuccIso`: Iteration of an autoequivalence commutes with applying it once
  more: the comparison is the identity after reassociating the recursion defining
  `Equivalence.powNat`.
* `DCAG.Equivalence.powNatInverseSuccIso`: Applying an autoequivalence cancels the first of its
  inverse iterates.
* `DCAG.Equivalence.powSuccIso`: the successor comparison for the integer iterates of an
  autoequivalence.
* `DCAG.SheafOfModules.TensorPower.tensorLeftIsoTensorRight`: Symmetry of the tensor product
  identifies tensoring on the left by `L` with tensoring on the right by `L`.
* `DCAG.SheafOfModules.TensorPower.tensorPowerEquivalence`: the autoequivalence obtained by
  tensoring on the right by `L` an integer number of times.
* `DCAG.SheafOfModules.TensorPower.tensorPower`: the `n`th tensor power of an invertible sheaf of
  modules `L`, for `n : ℤ`: the image of the structure sheaf under the `n`th power of the
  autoequivalence given by tensoring by `L`.
* `DCAG.SheafOfModules.TensorPower.tensorPowerOneIso`: the first tensor power is `L`: the sealed
  sheafification of the left unit constraint of the tensor product of presheaves of modules,
  followed by the counit of the sheafification adjunction.
* `DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso`: the successor comparison for tensor powers:
  tensoring the `n`th power by `L` once more gives the `(n + 1)`st power.
* `DCAG.SheafOfModules.TensorPower.tensorPowerReindex`: Reindexing tensor powers along an equality
  of integers.

## Main results

* `DCAG.Equivalence.powNatSuccIso_naturality`: the successor comparison for non-negative iterates is
  natural in the object.
* `DCAG.Equivalence.powNatInverseSuccIso_naturality`: the cancellation comparison for inverse
  iterates is natural in the object.
* `DCAG.Equivalence.powSuccIso_naturality`: the successor comparison for integer iterates is natural
  in the object the iterated autoequivalence is applied to.
* `DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor_iff`: tensoring on the right by
  `L` is an equivalence exactly when tensoring on the left by `L` is: the two functors are
  isomorphic.
* `DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor`: tensoring on the right by an
  invertible sheaf of modules is an equivalence.
* `DCAG.SheafOfModules.TensorPower.tensorPower_zero`: the zeroth tensor power is the structure
  sheaf.
* `DCAG.SheafOfModules.TensorPower.tensorPowerReindex_rfl`: Reindexing along a reflexive equality is
  the identity.
* `DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso_natural`: the successor comparison of the
  iteration defining the tensor powers is natural in the sheaf of modules the iterated
  autoequivalence is applied to.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG

namespace Equivalence

variable {A : Type u} [Category.{v} A]

/-- Iteration of an autoequivalence commutes with applying it once more: the comparison is the
identity after reassociating the recursion defining `Equivalence.powNat`. -/
noncomputable def powNatSuccIso (e : A ≌ A) :
    (n : ℕ) → (M : A) →
      e.functor.obj ((e.powNat n).functor.obj M) ≅ (e.powNat (n + 1)).functor.obj M
  | 0, _ => Iso.refl _
  | 1, _ => Iso.refl _
  | n + 2, M => powNatSuccIso e (n + 1) (e.functor.obj M)

/-- The successor comparison for non-negative iterates is natural in the object. -/
theorem powNatSuccIso_naturality (e : A ≌ A) :
    (n : ℕ) → (M N : A) → (f : M ⟶ N) →
      e.functor.map ((e.powNat n).functor.map f) ≫ (powNatSuccIso e n N).hom =
        (powNatSuccIso e n M).hom ≫ (e.powNat (n + 1)).functor.map f
  | 0, _, _, _ | 1, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 2, M, N, f =>
      powNatSuccIso_naturality e (n + 1) (e.functor.obj M) (e.functor.obj N) (e.functor.map f)

/-- Applying an autoequivalence cancels the first of its inverse iterates. -/
noncomputable def powNatInverseSuccIso (e : A ≌ A) :
    (n : ℕ) → (M : A) →
      e.functor.obj ((e.symm.powNat (n + 1)).functor.obj M) ≅ (e.symm.powNat n).functor.obj M
  | 0, M => e.counitIso.app M
  | 1, M => e.counitIso.app (e.inverse.obj M)
  | n + 2, M => powNatInverseSuccIso e (n + 1) (e.inverse.obj M)

/-- The cancellation comparison for inverse iterates is natural in the object. -/
theorem powNatInverseSuccIso_naturality (e : A ≌ A) :
    (n : ℕ) → (M N : A) → (f : M ⟶ N) →
      e.functor.map ((e.symm.powNat (n + 1)).functor.map f) ≫
          (powNatInverseSuccIso e n N).hom =
        (powNatInverseSuccIso e n M).hom ≫ (e.symm.powNat n).functor.map f
  | 0, _, _, f => e.counitIso.hom.naturality f
  | 1, _, _, f => e.counitIso.hom.naturality (e.inverse.map f)
  | n + 2, M, N, f =>
      powNatInverseSuccIso_naturality e (n + 1) (e.inverse.obj M) (e.inverse.obj N)
        (e.inverse.map f)

/-- The successor comparison for the integer iterates of an autoequivalence. -/
noncomputable def powSuccIso (e : A ≌ A) :
    (n : ℤ) → (M : A) →
      e.functor.obj ((e ^ n).functor.obj M) ≅ (e ^ (n + 1)).functor.obj M
  | Int.ofNat k, M => powNatSuccIso e k M
  | Int.negSucc 0, M => e.counitIso.app M
  | Int.negSucc (k + 1), M => powNatInverseSuccIso e (k + 1) M

/-- The successor comparison for integer iterates is natural in the object the iterated
autoequivalence is applied to. -/
theorem powSuccIso_naturality (e : A ≌ A) (n : ℤ) {M N : A} (f : M ⟶ N) :
    e.functor.map ((e ^ n).functor.map f) ≫ (powSuccIso e n N).hom =
      (powSuccIso e n M).hom ≫ (e ^ (n + 1)).functor.map f := by
  match n with
  | Int.ofNat k => exact powNatSuccIso_naturality e k M N f
  | Int.negSucc 0 => exact e.counitIso.hom.naturality f
  | Int.negSucc (k + 1) => exact powNatInverseSuccIso_naturality e (k + 1) M N f

end Equivalence

namespace SheafOfModules.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Symmetry of the tensor product identifies tensoring on the left by `L` with tensoring on the
right by `L`. -/
noncomputable def tensorLeftIsoTensorRight
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj L) := by
  letI := DCAG.hasSheafCompose_forget₂_commRingCat.{w, v, u} J
  exact (DCAG.SheafOfModules.TensorRaised.tensorRightRaisedIso.{u, v, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ L).symm

/-- Tensoring on the right by `L` is an equivalence exactly when tensoring on the left by `L` is:
the two functors are isomorphic. -/
theorem isEquivalence_tensorRightFunctor_iff
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence ↔
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).obj L)).IsEquivalence :=
  ⟨fun _ ↦ Functor.isEquivalence_of_iso (tensorLeftIsoTensorRight O hO L).symm,
    fun _ ↦ Functor.isEquivalence_of_iso (tensorLeftIsoTensorRight O hO L)⟩

/-- Tensoring on the right by an invertible sheaf of modules is an equivalence. -/
instance isEquivalence_tensorRightFunctor
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L)).IsEquivalence :=
  (isEquivalence_tensorRightFunctor_iff O hO L).mpr
    (DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence O hO L)

/-- The autoequivalence obtained by tensoring on the right by `L` an integer number of times. -/
@[implicit_reducible]
noncomputable def tensorPowerEquivalence
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] (n : ℤ) :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ≌
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).asEquivalence ^ n

/-- The `n`th tensor power of an invertible sheaf of modules `L`, for `n : ℤ`: the image of the
structure sheaf under the `n`th power of the autoequivalence given by tensoring by `L`. -/
@[stacks 01CU]
noncomputable def tensorPower
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] (n : ℤ) :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  (tensorPowerEquivalence O hO L n).functor.obj
    (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- The zeroth tensor power is the structure sheaf. -/
@[simp]
theorem tensorPower_zero
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] :
    tensorPower O hO L 0 = SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) := rfl

/-- The first tensor power is `L`: the sheafification of the left unit constraint of the
tensor product of presheaves of modules, followed by the counit of the sheafification adjunction. -/
noncomputable def tensorPowerOneIso
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] :
    tensorPower O hO L 1 ≅ L := by
  letI : MonoidalCategory (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj) :=
    inferInstanceAs (MonoidalCategory
      (PresheafOfModules.{w} (ringPresheaf O)))
  exact (DCAG.SheafOfModules.Tensor.sheafification
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso
      (λ_ ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩)).obj L)) ≪≫
    (asIso (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).counit).app L

/-- The successor comparison for tensor powers: tensoring the `n`th power by `L` once more gives the
`(n + 1)`st power. -/
noncomputable def tensorPowerSuccIso
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] (n : ℤ) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj
        (tensorPower O hO L n)).obj L ≅
      tensorPower O hO L (n + 1) :=
  Equivalence.powSuccIso (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).asEquivalence n
    (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- Reindexing tensor powers along an equality of integers. -/
noncomputable def tensorPowerReindex
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] {n m : ℤ} (h : n = m) :
    tensorPower O hO L n ≅ tensorPower O hO L m := by
  subst h
  exact Iso.refl _

/-- Reindexing along a reflexive equality is the identity. -/
@[simp]
theorem tensorPowerReindex_rfl
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] {n : ℤ} (h : n = n) :
    tensorPowerReindex O hO L h = Iso.refl _ := rfl

/-- The successor comparison of the iteration defining the tensor powers is natural in the sheaf of
modules the iterated autoequivalence is applied to. -/
theorem tensorPowerSuccIso_natural
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).IsEquivalence] (n : ℤ)
    {M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)} (f :
      M ⟶ N) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).map ((tensorPowerEquivalence O hO L n).functor.map f) ≫
        (Equivalence.powSuccIso (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).asEquivalence n N).hom =
      (Equivalence.powSuccIso (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).asEquivalence n M).hom ≫
        (tensorPowerEquivalence O hO L (n + 1)).functor.map f :=
  Equivalence.powSuccIso_naturality (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat)
        hO⟩).flip.obj L)).asEquivalence n f

end SheafOfModules.TensorPower

end DCAG

end
