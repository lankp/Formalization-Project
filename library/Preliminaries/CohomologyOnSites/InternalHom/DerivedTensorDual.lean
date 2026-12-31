/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorDual.lean and
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomOfAHomotopyColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
import Preliminaries.Tags.StacksAttribute

/-!
# The dual of an object of `D(O)` and the morphism `M ⊗ᴸ L^∨ ⟶ RSheafHom(L, M)`

Let `(C, O)` be a ringed site. The dual of `L ∈ D(O)` is `L^∨ = RSheafHom(L, O)`. Composition gives
a morphism `M ⊗ᴸ L^∨ ⟶ RSheafHom(L, M)` for every `M ∈ D(O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedDual`: the dual `L^∨`.
* `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom`: the morphism
  `M ⊗ᴸ L^∨ ⟶ RSheafHom(L, M)`.
* `AlgebraicGeometry.RingedSite.derivedInternalHomOfBifunctor`: the bifunctor `RSheafHom` as a
  derived internal Hom.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_naturality`,
  `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_naturality_source`: the morphism is
  natural in `M` and in `L`.

## References

* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The bifunctor `RSheafHom` with the isomorphisms `RSheafHom(A, B) ≅ SheafHom(A, B)` for `B`
K-injective, as a derived internal Hom. -/
abbrev derivedInternalHomOfBifunctor : DerivedInternalHom X where
  hom := derivedSheafHomBifunctor X
  homComparison A B _ := derivedSheafHomComparison X A B
  homComparison_natural f g := derivedSheafHomComparison_naturality X f g

/-- The bifunctor of `derivedInternalHomOfBifunctor` is `RSheafHom`. -/
@[simp]
lemma derivedInternalHomOfBifunctor_hom :
    (derivedInternalHomOfBifunctor X).hom = derivedSheafHomBifunctor X :=
  rfl

/-- The dual `L^∨ = RSheafHom(L, O)` of `L ∈ D(O)`. -/
abbrev derivedDual (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  ((derivedSheafHomBifunctor X).obj (op L)).obj (derivedStructureSheaf X)

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X)

/-- The morphism `M ⊗ᴸ L^∨ ⟶ RSheafHom(L, M)`: the isomorphism `M ≅ RSheafHom(O, M)` followed by the
composition `RSheafHom(O, M) ⊗ᴸ RSheafHom(L, O) ⟶ RSheafHom(L, M)`. -/
@[stacks 08JD "the canonical map"]
def derivedTensorDualToSheafHom
    (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (T.tensor.obj M).obj (derivedDual X L) ⟶
      ((derivedSheafHomBifunctor X).obj (op L)).obj M :=
  (T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫
    derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
      (derivedStructureSheaf X) M

/-- The morphism `M ⊗ᴸ L^∨ ⟶ RSheafHom(L, M)` is natural in `M`. -/
theorem derivedTensorDualToSheafHom_naturality
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    {M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (m : M ⟶ M') :
    (T.tensor.map m).app (derivedDual X L) ≫ derivedTensorDualToSheafHom X T L M' =
      derivedTensorDualToSheafHom X T L M ≫
        ((derivedSheafHomBifunctor X).obj (op L)).map m := by
  have h₁ : CommSq (derivedStructureSheafHomIso X M).inv m
      (((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map m)
      (derivedStructureSheafHomIso X M').inv :=
    CommSq.horiz_inv ⟨(derivedStructureSheafHomIso_naturality X m).symm⟩
  have h₂ := derivedSheafHomComposition_natural_target X T (derivedInternalHomOfBifunctor X) L
    (derivedStructureSheaf X) m
  rw [derivedSheafHomMap_id_left, derivedSheafHomMap_id_left, derivedTensorMap_id_right] at h₂
  exact (((h₁.map T.tensor).map ((evaluation _ _).obj (derivedDual X L))).horiz_comp ⟨h₂⟩).w.symm

/-- The morphism `M ⊗ᴸ L^∨ ⟶ RSheafHom(L, M)` is natural in `L`. -/
theorem derivedTensorDualToSheafHom_naturality_source
    {L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (f : L' ⟶ L)
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (T.tensor.obj M).map
          (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)) ≫
        derivedTensorDualToSheafHom X T L' M =
      derivedTensorDualToSheafHom X T L M ≫ ((derivedSheafHomBifunctor X).map f.op).app M := by
  have h₁ : CommSq ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L))
      ((T.tensor.obj M).map
        (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)))
      ((T.tensor.obj (((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).obj M)).map
        (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)))
      ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L')) :=
    ⟨((T.tensor.map (derivedStructureSheafHomIso X M).inv).naturality _).symm⟩
  have h₂ := derivedSheafHomComposition_natural_source X T (derivedInternalHomOfBifunctor X) f
    (derivedStructureSheaf X) M
  rw [derivedSheafHomMap_id_right, derivedSheafHomMap_id_right, derivedTensorMap_id_left] at h₂
  exact (h₁.horiz_comp ⟨h₂⟩).w.symm

end AlgebraicGeometry.RingedSite

end
