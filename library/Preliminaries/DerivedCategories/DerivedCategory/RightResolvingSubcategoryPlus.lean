/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightResolvingSubcategoryPlus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Localization.Resolution
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Bounded below derived categories through a right resolving exact functor

Let `F : C ⥤ D` be an exact fully faithful functor between abelian categories such that every
object of `D` is a subobject of an object in the image of `F`. Then `D⁺(D)` is the localization
of `K⁺(C)` at the morphisms that `K⁺(F)` turns into quasi-isomorphisms.

## Implementation notes

The right resolutions of a bounded below complex come from
`CochainComplex.exists_quasiIso_prop_isStrictlyGE` applied to the essential image of `F`, whose
terms are then lifted back along `F` term by term.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v₁ v₂ v₃ u₁ u₂ u₃ w

namespace CochainComplex

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]

/-- A cochain complex all of whose terms lie in the essential image of a fully faithful
additive functor is the image of a cochain complex of the source. -/
public theorem exists_iso_mapHomologicalComplex_of_forall_essImage
    (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful] (K : CochainComplex D ℤ)
    (hK : ∀ n, ∃ X : C, Nonempty (F.obj X ≅ K.X n)) :
    ∃ L : CochainComplex C ℤ,
      Nonempty ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ≅ K) := by
  choose X e using hK
  let e' (n : ℤ) : F.obj (X n) ≅ K.X n := Classical.choice (e n)
  let d (n : ℤ) : X n ⟶ X (n + 1) :=
    F.preimage ((e' n).hom ≫ K.d n (n + 1) ≫ (e' (n + 1)).inv)
  have hdd (n : ℤ) : d n ≫ d (n + 1) = 0 := by
    apply F.map_injective
    simp only [Functor.map_comp, F.map_zero]
    dsimp [d, e']
    rw [F.map_preimage, F.map_preimage]
    simp
  let L : CochainComplex C ℤ := CochainComplex.of X d hdd
  refine ⟨L, ⟨HomologicalComplex.Hom.isoOfComponents (fun i => e' i) (fun i j hij => ?_)⟩⟩
  obtain rfl : j = i + 1 := by simpa using hij.symm
  change (e' i).hom ≫ K.d i (i + 1) =
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).d i (i + 1) ≫ (e' (i + 1)).hom
  simp only [Functor.mapHomologicalComplex_obj_d, L, CochainComplex.of_d]
  simp [d, e']

end CochainComplex

end
