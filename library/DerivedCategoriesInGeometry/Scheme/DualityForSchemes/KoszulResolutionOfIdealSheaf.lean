/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulResolutionOfIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.SheavesOfModules.SectionOfTop
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Divisors.ClosedComposition
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.KoszulRegularSmoothCover
public import SchemeTheory.Divisors.RegularOpenIndependence
public import SchemeTheory.Divisors.RegularSequence.KoszulAcyclicity
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal
public import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# A Koszul-regular ideal sheaf is locally resolved by a Koszul complex

Let `X` be a ringed space and `f₁, …, f_r` sections over an open `U` whose Koszul complex is exact
in positive degrees. Then the augmentation `K_•(O_U, f₁, …, f_r) ⟶ (O_U/I)[0]` is a
quasi-isomorphism on `X|_U`.

## Main definitions

* `DCAG.RegularSequence.koszulHomOfSections`: the morphism `(O♯)ʳ ⟶ O♯` given by `r` global
  sections.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegular_germSequence_restrict`:
  Koszul-regularity of the germs of sections over `U` may be read on `X|_U`.
* `DCAG.RegularSequence.quasiIso_koszulAugmentation_restrict`: the quasi-isomorphism.

## References

* [Stacks Project, Tag 063D](https://stacks.math.columbia.edu/tag/063D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.RingedSpace

universe u

namespace DCAG.RegularSequence

variable {X : TopCat.{u}} (Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u})
  {r : ℕ} (f : Fin r → ↑(Osharp.obj.obj (op (⊤ : Opens ↥X))))

/-- The morphism `(O♯)ʳ ⟶ O♯` of sheaves of modules that takes the `k`-th generator to the global
section `f k`. -/
def koszulHomOfSections :
    koszulFreeSheaf Osharp r ⟶
      SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp) :=
  (SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).freeHomEquiv.symm
    fun k ↦ DCAG.PresheafOfModules.sectionOfTop _ (f k.down)

/-- The morphism given by a sequence of global sections has these as its values on the generators.
-/
theorem freeHomEquiv_koszulHomOfSections (k : Fin r) :
    ((SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).freeHomEquiv
      (koszulHomOfSections Osharp f) (ULift.up k)).val (op (⊤ : Opens ↥X)) = f k := by
  rw [koszulHomOfSections, Equiv.apply_symm_apply]
  exact DCAG.PresheafOfModules.sectionOfTop_val_top _ _

/-- The Koszul complex of a sequence of global sections whose germs are Koszul-regular at every
point is a resolution of the quotient. -/
theorem quasiIso_koszulAugmentation_koszulHomOfSections
    (h : ∀ x : ↥X, Koszul.IsKoszulRegular fun k ↦
      TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x) (f k)) :
    QuasiIso (koszulAugmentation (koszulHomOfSections Osharp f)) :=
  quasiIso_koszulAugmentation_of_forall_germ_isKoszulRegular _ f
    (freeHomEquiv_koszulHomOfSections Osharp f) h

end DCAG.RegularSequence

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

open DCAG.AlgebraicGeometry.QuasiRegular

/-- If the germs at `x` of a sequence of sections over `U` are Koszul-regular, so are the germs of
the corresponding global sections of `X|_U`. -/
theorem isKoszulRegular_germSequence_restrict (X : RingedSpace.{u}) (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (x : ↥(X.restrict U.isOpenEmbedding))
    (h : Koszul.IsKoszulRegular (germFamily X U f x.1 x.2)) :
    Koszul.IsKoszulRegular (germSequence (X.restrict U.isOpenEmbedding)
      (fun j ↦ sectionOnRestriction X U (f j)) x) := by
  have key := DCAG.AlgebraicGeometry.isKoszulRegular_map_ringEquiv
    (restrictStalkEquiv X U x.1 x.2).symm h
  have heq : (fun k ↦ (restrictStalkEquiv X U x.1 x.2).symm (germFamily X U f x.1 x.2 k)) =
      germSequence (X.restrict U.isOpenEmbedding)
        (fun j ↦ sectionOnRestriction X U (f j)) x := by
    funext k
    rw [← restrictStalkEquiv_germSequence X U f x.1 x.2 k]
    exact (restrictStalkEquiv X U x.1 x.2).symm_apply_apply _
  rwa [heq] at key

end DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.RegularSequence

open DCAG.AlgebraicGeometry.RegularIdealSheaf DCAG.AlgebraicGeometry.QuasiRegular

/-- If the Koszul complex of a sequence of sections over `U` is exact in positive degrees, it is a
resolution of the quotient on the ringed space `X|_U`. -/
theorem quasiIso_koszulAugmentation_restrict (X : RingedSpace.{u}) (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U))
    (h : IsKoszulSequenceExactOn X U f (fun j ↦ 0 < j)) :
    QuasiIso (koszulAugmentation (koszulHomOfSections (X.restrict U.isOpenEmbedding).sheaf
      (fun j ↦ sectionOnRestriction X U (f j)))) :=
  quasiIso_koszulAugmentation_koszulHomOfSections _ _ fun x ↦
    isKoszulRegular_germSequence_restrict X U f x
      ((isKoszulSequenceExactOn_iff_forall_germ_isKoszulRegular X U f).1 h x.1 x.2)

end DCAG.RegularSequence
