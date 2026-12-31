/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/VectorBundleKGroup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.FlatTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.TensorFinitePresentation.Basic

/-!
# Finite locally free modules and tensor products

Zero, the structure sheaf and tensor products of finite locally free modules on a scheme are finite
locally free.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorObjRingedSpace`: the tensor product of two sheaves of
  modules.

## Main results

* `AlgebraicGeometry.VectorBundleKZero.isFiniteLocallyFree_tensorObj`: tensor products, [Stacks,
  Tag 0FDK].

## References

* [Stacks Project, Tag 0FDK](https://stacks.math.columbia.edu/tag/0FDK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ZeroObject
open DCAG.FiniteLocallyFree DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The tensor product of two sheaves of modules on a scheme, on the underlying ringed space.  See
[SGA, 4 IV 12.7]. -/
noncomputable abbrev Scheme.Modules.tensorObjRingedSpace (M N : X.Modules) : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (M)).obj (N))

namespace VectorBundleKZero

variable {X}

/-- The free module on the empty set is zero. -/
theorem isZero_free_pempty (X : Scheme.{u}) :
    IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  refine (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}).freeHomEquiv.injective ?_
  funext i
  exact PEmpty.elim i

/-- The zero module is finite locally free. -/
instance isFiniteLocallyFree_zero (X : Scheme.{u}) :
    IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) (0 : X.Modules) :=
  IsFiniteLocallyFree.of_iso (R := X.ringCatSheaf)
    (M := SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1})
    (isZero_free_pempty X).isoZero

end VectorBundleKZero

section Tensor

variable {X}

/-- The structure sheaf is finite locally free. -/
instance isFiniteLocallyFree_unit (X : Scheme.{u}) :
    IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf)
      (SheafOfModules.unit X.ringCatSheaf) :=
  @IsFiniteLocallyFree.of_iso.{u, u, u} _ _ _ _ _ _
    (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}) _
    (DCAG.SheafOfModules.Site.freePUnitIso (R := X.ringCatSheaf)) inferInstance

/-- **Stacks Project, Tag 0FDK.** The tensor product of two finite locally free modules on a scheme
is finite locally free. -/
instance isFiniteLocallyFree_tensorObj (M N : X.Modules)
    [hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M]
    [hN : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) N] :
    IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf)
      (Scheme.Modules.tensorObjRingedSpace X M N) := by
  have hflat : AlgebraicGeometry.SheafOfModules.IsFlat
      (C := TopologicalSpace.Opens X.toTopCat) (J := Opens.grothendieckTopology X.toTopCat)
      (O := X.sheaf) (Scheme.Modules.tensorObjRingedSpace X M N) :=
    DCAG.SheafOfModules.FlatTensor.isFlat_tensor M N
      (Scheme.Modules.isFlat_of_isFiniteLocallyFree M)
      (Scheme.Modules.isFlat_of_isFiniteLocallyFree N)
  have hfp : SheafOfModules.IsFinitePresentation.{u, u, u}
      (Scheme.Modules.tensorObjRingedSpace X M N) :=
    @AlgebraicGeometry.SheafOfModules.tensorSheaf_isFinitePresentation X.toRingedSpace M N
      (isFinitePresentation M) (isFinitePresentation N)
  have hslice : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := X.ringCatSheaf) (Scheme.Modules.tensorObjRingedSpace X M N) :=
    ((Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae
      (Scheme.Modules.tensorObjRingedSpace X M N)).out 1 4).mp (And.intro hflat hfp)
  exact DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree
    (Scheme.Modules.tensorObjRingedSpace X M N) (hM := hslice)

end Tensor

end AlgebraicGeometry
