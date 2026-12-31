/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/AcyclicModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange

/-!
# An acyclic K-flat complex of modules annihilates every tensor product

Let `R` be a commutative ring and `C` a cochain complex of `R`-modules which is both acyclic
and K-flat. Then `Tot(G ⊗_R C)` is acyclic for *every* complex `G`, with no hypothesis on `G`
at all, and the same holds after base change along a ring map `R → S` for every complex of
`S`-modules.

## Main results

* `CochainComplex.KFlat.kFlatLeft_of_kFlat`: a K-flat complex of `R`-modules is K-flat in the
  left variable of the tensor product.
* `CochainComplex.KFlat.acyclic_tensorObj_of_kFlat_of_acyclic`: the statement above.
* `CochainComplex.KFlat.acyclic_tensorObj_extendScalars_of_kFlat_of_acyclic`: its form after
  extension of scalars along `φ : R →+* S`.

## References

* [The Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [The Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
* [The Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

namespace CochainComplex.KFlat

universe u v uR uS

section SameRing

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct ModuleCat.liftedModuleMonoidal
  ModuleCat.liftedModuleMonoidalPreadditive ModuleCat.liftedModuleSymmetric

variable {R : Type u} [CommRing R]

/-- A K-flat complex of `R`-modules is K-flat in the left variable of the tensor product:
`Tot(K ⊗_R G)` is acyclic for every acyclic `G`. -/
theorem kFlatLeft_of_kFlat {K : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (hK : CochainComplex.KFlat.{u, v} K) :
    CochainComplex.KFlatBifunctor.KFlatLeft (curriedTensor (ModuleCat.{max u v} R)) K :=
  (CochainComplex.KFlatBifunctor.kFlatLeft_iff_kFlat_flip _ K).2
    (CochainComplex.KFlatBifunctor.kFlat_of_natIso _ _
      (BraidedCategory.curriedBraidingNatIso (ModuleCat.{max u v} R)) hK)

/-- An acyclic K-flat complex of `R`-modules makes `Tot(G ⊗_R C)` acyclic for every complex
`G` of `R`-modules. -/
theorem acyclic_tensorObj_of_kFlat_of_acyclic {C : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (hC : CochainComplex.KFlat.{u, v} C) (hCac : C.Acyclic)
    (G : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    (HomologicalComplex.tensorObj G C).Acyclic := by
  obtain ⟨P, q, hP, -, hq, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, v} G
  exact CochainComplex.KFlatBifunctor.acyclic_totalComplex_of_kFlat_of_acyclic
    (curriedTensor (ModuleCat.{max u v} R)) hC hCac q hq (kFlatLeft_of_kFlat hP)

end SameRing

section BaseChange

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

/-- An acyclic K-flat complex of `R`-modules makes `Tot(G ⊗_S (S ⊗_R C))` acyclic for every
complex `G` of `S`-modules, for any ring map `φ : R →+* S`. -/
theorem acyclic_tensorObj_extendScalars_of_kFlat_of_acyclic (φ : R →+* S)
    {C : CochainComplex (ModuleCat.{max v uR uS} R) ℤ}
    (hC : CochainComplex.KFlat.{uR, max v uS} C) (hCac : C.Acyclic)
    (G : CochainComplex (ModuleCat.{max v uR uS} S) ℤ) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidalStruct.{uS, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidal.{uS, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uS, max v uR};
  (HomologicalComplex.tensorObj G
      ((CochainComplex.extendScalarsLarge.{v, uR, uS} φ).obj C)).Acyclic :=
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidalStruct.{uS, max v uR};
  let : MonoidalCategory (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidal.{uS, max v uR};
  let : MonoidalPreadditive (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uS, max v uR};
  by
  refine (CochainComplex.restrictScalarsLarge_acyclic_iff.{v} φ _).1 ?_
  exact HomologicalComplex.Acyclic.of_iso
    (CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso.{uR, uS, v} φ C G).symm
    (acyclic_tensorObj_of_kFlat_of_acyclic.{uR, max v uS} hC hCac
      ((CochainComplex.restrictScalarsLarge.{v} φ).obj G))

end BaseChange

end CochainComplex.KFlat

end
