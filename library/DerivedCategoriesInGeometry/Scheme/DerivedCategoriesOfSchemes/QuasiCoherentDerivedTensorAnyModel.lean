/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedTensorAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor

/-!
# Derived tensor products of complexes with quasi-coherent cohomology

For a scheme `X`, the derived tensor product of two complexes with quasi-coherent cohomology has
quasi-coherent cohomology.  This is [Stacks, Tag 08DX], part (1), at any model of `D(𝒪_X)`.

## Main results

* `DCAG.Duality.isQuasicoherent_homology_tensorComplex`: the statement for the tensor product with
  a K-flat complex.
* `DCAG.Duality.isQuasicoherent_homology_derivedTensor_anyModel`: the statement for the derived
  tensor product.

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite

universe w u

namespace DCAG.Duality

/-! ### Complexes -/

/-- Let `C` and `P` be complexes of `𝒪_X`-modules with quasi-coherent cohomology and let `P` be
K-flat.  Then `Tot(C ⊗ P)` has quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_tensorComplex (X : Scheme.{u})
    (C P : CochainComplex (Modules X.toRingedSpace.sheaf) ℤ)
    (hP : DCAG.SheafOfModules.KFlat X.toRingedSpace.sheaf P)
    (hC : ∀ j : ℤ, (C.homology j).IsQuasicoherent)
    (hPq : ∀ j : ℤ, (P.homology j).IsQuasicoherent) (i : ℤ) :
    ((((DCAG.SheafOfModules.Tensor.tensorComplex X.toRingedSpace.sheaf).obj C).obj
      P).homology i).IsQuasicoherent := by
  have hCQ : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj
      (DerivedCategory.Q.obj C)).IsQuasicoherent := fun j ↦
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctorFactors (Modules X.toRingedSpace.sheaf) j).app C).symm
      (hC j)
  have hPQ : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj
      (DerivedCategory.Q.obj P)).IsQuasicoherent := fun j ↦
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctorFactors (Modules X.toRingedSpace.sheaf) j).app P).symm
      (hPq j)
  have h08 := isQuasicoherent_homology_derivedTensor X
    ⟨DerivedCategory.Q.obj C, hCQ⟩ ⟨DerivedCategory.Q.obj P, hPQ⟩ i
  refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctorFactors (Modules X.toRingedSpace.sheaf) i).app
      (((DCAG.SheafOfModules.Tensor.tensorComplex X.toRingedSpace.sheaf).obj C).obj P)) ?_
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor X.Modules i).mapIso
      ((DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparisonRight C P hP)) h08

/-! ### The derived category -/

/-- If the complex `C` represents an object with quasi-coherent cohomology, then `C` has
quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_of_iso {X : Scheme.{u}}
    [HasDerivedCategory.{w} (Modules X.toRingedSpace.sheaf)]
    {C : CochainComplex (Modules X.toRingedSpace.sheaf) ℤ}
    {E : DerivedCategory (Modules X.toRingedSpace.sheaf)} (e : DerivedCategory.Q.obj C ≅ E)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules X.toRingedSpace.sheaf) j).obj E).IsQuasicoherent) (j : ℤ) :
    (C.homology j).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctorFactors (Modules X.toRingedSpace.sheaf) j).app C)
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor (Modules X.toRingedSpace.sheaf) j).mapIso e).symm (hE j))

/-- **Stacks Project, Tag 08DX, part (1).** Let `E` and `A` be complexes with quasi-coherent
cohomology on a scheme `X`.  Then `E ⊗ A` in `D(𝒪_X)` has quasi-coherent cohomology.  Any model of
`D(𝒪_X)` may be used. -/
@[stacks 08DX "part (1)"]
theorem isQuasicoherent_homology_derivedTensor_anyModel (X : Scheme.{u})
    [HasDerivedCategory.{w} (Modules X.toRingedSpace.sheaf)]
    (E A : DerivedCategory (Modules X.toRingedSpace.sheaf))
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules X.toRingedSpace.sheaf) j).obj E).IsQuasicoherent)
    (hA : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (Modules X.toRingedSpace.sheaf) j).obj A).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (Modules X.toRingedSpace.sheaf) i).obj
      (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj E).obj A)).IsQuasicoherent := by
  obtain ⟨P, f, hP, hf⟩ := exists_kFlat_quasiIso X.toRingedSpace.sheaf
    (DerivedCategory.Q.objPreimage A)
  have hiso := (DerivedCategory.isIso_Q_map_iff_quasiIso
    (C := Modules X.toRingedSpace.sheaf) f).2 hf
  have eA : (DerivedCategory.Q.obj P : DerivedCategory (Modules X.toRingedSpace.sheaf)) ≅ A :=
    @asIso _ _ _ _ (DerivedCategory.Q.map f) hiso ≪≫ DerivedCategory.Q.objObjPreimageIso A
  set C := DerivedCategory.Q.objPreimage E with hCdef
  have eE : (DerivedCategory.Q.obj C : DerivedCategory (Modules X.toRingedSpace.sheaf)) ≅ E :=
    DerivedCategory.Q.objObjPreimageIso E
  have e : (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj E).obj A) ≅
      DerivedCategory.Q.obj
        (((DCAG.SheafOfModules.Tensor.tensorComplex X.toRingedSpace.sheaf).obj C).obj P) :=
    (((derivedTensorProductFunctor X.toRingedSpace.sheaf).mapIso eE).app A).symm ≪≫
      (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj
        (DerivedCategory.Q.obj C)).mapIso eA).symm ≪≫
      (canonicalDerivedTensorProduct X.toRingedSpace.sheaf).comparisonRight C P hP
  refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor (Modules X.toRingedSpace.sheaf) i).mapIso e).symm ?_
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctorFactors (Modules X.toRingedSpace.sheaf) i).app _).symm
    (isQuasicoherent_homology_tensorComplex X C P hP
      (isQuasicoherent_homology_of_iso eE hE) (isQuasicoherent_homology_of_iso eA hA) i)

end DCAG.Duality

end
