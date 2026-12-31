/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/GradedAlgebraSheafQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Quasi-coherence of the algebra sheaf of a graded algebra, and of `Sym(ℰ)`

The algebra sheaf of a graded algebra in nonnegative degrees is, as a module, the coproduct of its
homogeneous parts, and is quasi-coherent if that coproduct is. In particular the symmetric algebra
of a quasi-coherent module is quasi-coherent ([Stacks, Tag 01CK]).

## Main definitions

* `DCAG.RelativeSpec.gradedCoprodIsoUnderlyingModule`: The module underlying
  `DCAG.RelativeSpec.gradedAlgebraSheaf` of a graded algebra concentrated in nonnegative degrees is
  the coproduct of its homogeneous pieces.

## Main results

* `DCAG.RelativeSpec.isQuasicoherent_gradedAlgebraSheaf`: The algebra sheaf of a graded algebra in
  nonnegative degrees is quasi-coherent if the coproduct of its homogeneous parts is.

## References

* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
* [Stacks Project, Tag 01M2](https://stacks.math.columbia.edu/tag/01M2)
* [Stacks Project, Tag 05JS](https://stacks.math.columbia.edu/tag/05JS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeSpec

variable (X : Scheme.{u}) (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)
  (hc : ∀ (i j : ℤ) (W : (Opens ↥X)ᵒᵖ) (a : (A.piece i).val.obj W) (b : (A.piece j).val.obj W),
    HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))

/-- The sheafification unit of the ungraded realization is compatible with the structure map of
the graded algebra and the structure morphism of `DCAG.RelativeSpec.gradedAlgebraSheaf`. -/
theorem structureHom_comp_toTotalSheaf :
    A.toPresheafGradedAlgebra.structureHom ≫
        A.toPresheafGradedAlgebra.toTotalSheaf (Opens.grothendieckTopology (X : TopCat)) =
      (AlgebraSheaf.structureMap (gradedAlgebraSheaf X A hc)).hom :=
  rfl

/-- The sheafification unit of the ungraded realization is locally injective. -/
theorem isLocallyInjective_toTotalSheaf :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (X : TopCat))
      (A.toPresheafGradedAlgebra.toTotalSheaf (Opens.grothendieckTopology (X : TopCat))) :=
  ⟨fun x y h ↦ Presheaf.equalizerSieve_mem (Opens.grothendieckTopology (X : TopCat))
    (CategoryTheory.toSheafify (Opens.grothendieckTopology (X : TopCat))
      A.toPresheafGradedAlgebra.totalPresheaf) x y h⟩

/-- The sheafification unit of the ungraded realization is locally surjective. -/
theorem isLocallySurjective_toTotalSheaf :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (X : TopCat))
      (A.toPresheafGradedAlgebra.toTotalSheaf (Opens.grothendieckTopology (X : TopCat))) :=
  ⟨fun s ↦ Presheaf.imageSieve_mem (Opens.grothendieckTopology (X : TopCat))
    (CategoryTheory.toSheafify (Opens.grothendieckTopology (X : TopCat))
      A.toPresheafGradedAlgebra.totalPresheaf) s⟩

/-- The comparison morphism from the direct sum of the homogeneous components to the module
underlying `DCAG.RelativeSpec.gradedAlgebraSheaf`. -/
def gradedDirectSumHom :
    DCAG.directSum (fun n : ℤ ↦ (A.piece n).val) ⟶
      (AlgebraSheaf.underlyingModule (gradedAlgebraSheaf X A hc)).val :=
  DCAG.GradedAlgebra.directSumHom A.toPresheafGradedAlgebra
    (AlgebraSheaf.structureMap (gradedAlgebraSheaf X A hc))
    (A.toPresheafGradedAlgebra.toTotalSheaf _) (structureHom_comp_toTotalSheaf X A hc)

/-- `DCAG.RelativeSpec.gradedDirectSumHom`, restricted to the nonnegative degrees. -/
def gradedCoprodDirectSumHom :
    DCAG.directSum (fun n : ℕ ↦ (A.piece (n : ℤ)).val) ⟶
      (AlgebraSheaf.underlyingModule (gradedAlgebraSheaf X A hc)).val :=
  DCAG.directSumNatToInt (fun n : ℤ ↦ (A.piece n).val) ≫ gradedDirectSumHom X A hc

/-- The module underlying `DCAG.RelativeSpec.gradedAlgebraSheaf` of a graded algebra concentrated in
nonnegative degrees is the coproduct of its homogeneous pieces. -/
def gradedCoprodIsoUnderlyingModule (hzero : ∀ n : ℤ, n < 0 → IsZero (A.piece n)) :
    (∐ fun n : ℕ ↦ A.piece (n : ℤ)) ≅
      AlgebraSheaf.underlyingModule (gradedAlgebraSheaf X A hc) :=
  (DCAG.sheafifyDirectSumIso (fun n : ℕ ↦ A.piece (n : ℤ))).symm ≪≫
    DCAG.sheafifyIsoOfLocallyBijective (gradedCoprodDirectSumHom X A hc)
      (DCAG.isLocallyInjective_toPresheaf_map_comp _ _ _
        (DCAG.isLocallyInjective_directSumNatToInt _ _
          fun n hn U ↦ DCAG.subsingleton_of_isZero (hzero n hn) U)
        (DCAG.GradedAlgebra.isLocallyInjective_toPresheaf_map_directSumHom _ _ _ _
          (isLocallyInjective_toTotalSheaf X A)))
      (DCAG.isLocallySurjective_toPresheaf_map_comp _ _ _
        (DCAG.isLocallySurjective_directSumNatToInt _ _
          fun n hn U ↦ DCAG.subsingleton_of_isZero (hzero n hn) U)
        (DCAG.GradedAlgebra.isLocallySurjective_toPresheaf_map_directSumHom _ _ _ _
          (isLocallySurjective_toTotalSheaf X A)))

/-- The algebra sheaf of a graded algebra in nonnegative degrees is quasi-coherent if the coproduct
of its homogeneous parts is. -/
theorem isQuasicoherent_gradedAlgebraSheaf (hzero : ∀ n : ℤ, n < 0 → IsZero (A.piece n))
    (hqc : (∐ fun n : ℕ ↦ A.piece (n : ℤ)).IsQuasicoherent) :
    AlgebraSheaf.IsQuasicoherent (gradedAlgebraSheaf X A hc) :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (gradedCoprodIsoUnderlyingModule X A hc hzero) hqc

end DCAG.RelativeSpec
