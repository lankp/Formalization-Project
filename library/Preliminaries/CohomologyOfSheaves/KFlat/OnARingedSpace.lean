/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/OnARingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
import Preliminaries.MoreOnAlgebra.HomologyColimit
import Preliminaries.ModulesOnSites.FlatTensorShortExact
import Preliminaries.DerivedCategories.Shift.ComputesShift
import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite

/-!
# K-flat complexes on a ringed space

A complex `K` of modules on a ringed space `X` is K-flat when `Tot(G ⊗_{O_X} K)` is acyclic for
every acyclic complex `G`. Every complex has a K-flat resolution, bounded above complexes of flat
modules are K-flat, and K-flatness is preserved by mapping cones.

## Main definitions

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat`: K-flatness of a cochain complex of
  `O_X`-modules on a ringed space.

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.exists_kFlatResolution`: every complex of
  `O_X`-modules is the target of a termwise surjective quasi-isomorphism from a K-flat complex with
  flat terms.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_of_boundedAbove_of_flat`: a bounded
  above complex of flat `O_X`-modules is K-flat.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_mappingCone`: the mapping cone of a map
  of K-flat complexes is K-flat.

## References

* [Stacks Project, Tag 06Y9](https://stacks.math.columbia.edu/tag/06Y9)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

universe u

variable (X : RingedSpace.{u, u})

/-- `⊗_{O_X}` is additive in its first variable. -/
instance sheafTensor_additive :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u}
    (C := Opens X.carrier) X.sheaf

/-- `- ⊗_{O_X} F` is additive. -/
instance sheafTensor_flip_additive
    (F : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj F).Additive where
  map_add {_ _ f g} := congrArg (fun α ↦ NatTrans.app α F)
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).map_add (f := f) (g := g))

/-- `M ⊗_{O_X} -` is additive. -/
instance sheafTensor_obj_additive
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u}
    (C := Opens X.carrier) X.sheaf M

/-- The total complex of the tensor double complex of two complexes of `O_X`-modules exists. -/
instance hasMapBifunctor_sheafTensor
    (K L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) ℤ) :
    letI : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).Additive :=
      DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u} X.sheaf
    letI : ∀ left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf),
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj left).Additive :=
      DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.sheaf
    HomologicalComplex.HasMapBifunctorReg K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
      (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u, u, u, u, u}
    (C := Opens X.carrier) X.sheaf K L

/-- The category of `O_X`-modules, written with the sheaf of rings
`DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf` of the tensor product. It is
`StrictlyPerfect.OXMod X` by `rfl`. -/
abbrev Modules : Type (u + 1) :=
  SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)

/-- A complex of `O_X`-modules is **K-flat** when `Tot(G ⊗_{O_X} K)` is acyclic for every
acyclic complex `G` of `O_X`-modules. -/
abbrev KFlat (K : CochainComplex (Modules X) ℤ) : Prop :=
  letI : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).Additive :=
    DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u} X.sheaf
  letI : ∀ left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf),
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj left).Additive :=
    DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.sheaf
  CochainComplex.KFlatBifunctor.KFlat
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) K

/-- Every complex of `O_X`-modules is the target of a termwise surjective quasi-isomorphism from a
K-flat complex with flat terms. -/
theorem exists_kFlatResolution (G : CochainComplex (Modules X) ℤ) :
    ∃ (K : CochainComplex (Modules X) ℤ) (p : K ⟶ G), KFlat X K ∧
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) (K.X i)) ∧
      QuasiIso p ∧ ∀ i : ℤ, Epi (p.f i) :=
  DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution (R := X.sheaf) G

/-- A bounded above complex of flat `O_X`-modules is K-flat. -/
theorem kFlat_of_boundedAbove_of_flat (K : CochainComplex (Modules X) ℤ)
    (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := X.sheaf) (K.X i)) :
    KFlat X K :=
  let : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).Additive :=
    DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u} X.sheaf
  let : ∀ left : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf),
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj left).Additive :=
    DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u} X.sheaf
  DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat (R := X.sheaf) K hbound hflat

/-- The mapping cone of a morphism of K-flat complexes is K-flat. -/
theorem kFlat_mappingCone {K L : CochainComplex (Modules X) ℤ} (α : K ⟶ L)
    (hK : KFlat X K) (hL : KFlat X L) : KFlat X (CochainComplex.mappingCone α) :=
  CochainComplex.KFlatBifunctor.kFlat_obj₃_of_distTriang _ _ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished α) hK hL

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end
