/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/ModuleRlimTensorLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse

/-!
# Natural transformations on a derived category from a class of resolutions

Let `P` be a class of cochain complexes over an abelian category `B` such that every complex
receives a quasi-isomorphism from one in `P`.  Morphisms `F(QK) ⟶ G(QK)` for the complexes `K`
in `P`, natural in the maps of complexes, extend to a natural transformation `F ⟶ G` of functors on
`D(B)`.

## Main definitions

* `ModuleSystemRlimTensor.resolutionComplex`, `ModuleSystemRlimTensor.resolutionIso`: a resolution
  in `P` of an object of `D(B)`.
* `ModuleSystemRlimTensor.natTransOfResolutions`: the natural transformation.
* `ModuleSystemRlimTensor.natIsoOfResolutions`: the natural isomorphism, if the given morphisms are
  isomorphisms.

## Main results

* `ModuleSystemRlimTensor.map_comp_eq_of_resolutions`: the given morphisms are natural in all
  morphisms of `D(B)`.

## References

* [Stacks Project, Tag 091K](https://stacks.math.columbia.edu/tag/091K)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ModuleSystemRlimTensor

/-- A complex in the class `P` that is isomorphic to `X` in the derived category. -/
def resolutionComplex {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (X : DerivedCategory B) : CochainComplex B ℤ :=
  (hP (DerivedCategory.Q.objPreimage X)).choose

/-- The complex `resolutionComplex P hP X` belongs to `P`. -/
theorem resolutionComplex_prop {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (X : DerivedCategory B) : P (resolutionComplex P hP X) :=
  (hP (DerivedCategory.Q.objPreimage X)).choose_spec.choose_spec.1

/-- The isomorphism in `D(B)` of the class of `resolutionComplex P hP X` with `X`. -/
def resolutionIso {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (X : DerivedCategory B) : DerivedCategory.Q.obj (resolutionComplex P hP X) ≅ X :=
  letI s : resolutionComplex P hP X ⟶ DerivedCategory.Q.objPreimage X :=
    (hP (DerivedCategory.Q.objPreimage X)).choose_spec.choose
  haveI : QuasiIso s := (hP (DerivedCategory.Q.objPreimage X)).choose_spec.choose_spec.2
  asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso X

/-- Morphisms on the complexes in `P` that are natural in the maps of complexes are natural in all
morphisms of `D(B)`. -/
theorem map_comp_eq_of_resolutions {B D : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] [Category* D]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : DerivedCategory B ⥤ D)
    (e : ∀ K, P K → (F.obj (DerivedCategory.Q.obj K) ⟶ G.obj (DerivedCategory.Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (DerivedCategory.Q.map f) ≫ e L hL = e K hK ≫ G.map (DerivedCategory.Q.map f))
    (K L : CochainComplex B ℤ) (hK : P K) (hL : P L)
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    F.map f ≫ e L hL = e K hK ≫ G.map f := by
  obtain ⟨M, s, hs, t, ht⟩ := DerivedCategory.right_fac f
  obtain ⟨N, w, hN, hw⟩ := hP M
  have := hs
  have := hw
  let a := w ≫ s
  let b := w ≫ t
  have ha : IsIso (DerivedCategory.Q.map a) := by
    dsimp [a]
    rw [Functor.map_comp]
    infer_instance
  have hab : DerivedCategory.Q.map a ≫ f = DerivedCategory.Q.map b := by
    simp [a, b, ht, Functor.map_comp]
  apply (cancel_epi (F.map (DerivedCategory.Q.map a))).mp
  calc
    _ = F.map (DerivedCategory.Q.map b) ≫ e L hL := by
      rw [← F.map_comp_assoc, hab]
    _ = e N hN ≫ G.map (DerivedCategory.Q.map b) := he N L hN hL b
    _ = F.map (DerivedCategory.Q.map a) ≫ e K hK ≫ G.map f := by
      rw [← Category.assoc, he N K hN hK a, Category.assoc, ← G.map_comp, hab]

/-- The natural transformation `F ⟶ G` on `D(B)` given by morphisms `F(QK) ⟶ G(QK)` for the
complexes `K` in `P` that are natural in the maps of complexes. -/
def natTransOfResolutions
    {B D : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [Category* D]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : DerivedCategory B ⥤ D)
    (e : ∀ K, P K → (F.obj (DerivedCategory.Q.obj K) ⟶ G.obj (DerivedCategory.Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (DerivedCategory.Q.map f) ≫ e L hL =
        e K hK ≫ G.map (DerivedCategory.Q.map f)) : F ⟶ G where
  app X := F.map (resolutionIso P hP X).inv ≫ e _ (resolutionComplex_prop P hP X) ≫
    G.map (resolutionIso P hP X).hom
  naturality X Y f := by
    have h := map_comp_eq_of_resolutions P hP F G e he _ _ (resolutionComplex_prop P hP X)
      (resolutionComplex_prop P hP Y)
      ((resolutionIso P hP X).hom ≫ f ≫ (resolutionIso P hP Y).inv)
    apply (cancel_epi (F.map (resolutionIso P hP X).hom)).mp
    apply (cancel_mono (G.map (resolutionIso P hP Y).inv)).mp
    simpa [Functor.map_comp, Category.assoc] using h

/-- The component of `natTransOfResolutions` at `X` is the given morphism at the resolution of `X`,
conjugated by `resolutionIso`. -/
theorem natTransOfResolutions_app
    {B D : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [Category* D]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : DerivedCategory B ⥤ D)
    (e : ∀ K, P K → (F.obj (DerivedCategory.Q.obj K) ⟶ G.obj (DerivedCategory.Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (DerivedCategory.Q.map f) ≫ e L hL =
        e K hK ≫ G.map (DerivedCategory.Q.map f)) (X : DerivedCategory B) :
    (natTransOfResolutions P hP F G e he).app X =
      F.map (resolutionIso P hP X).inv ≫ e _ (resolutionComplex_prop P hP X) ≫
        G.map (resolutionIso P hP X).hom := rfl

/-- The natural isomorphism `F ≅ G` on `D(B)` given by isomorphisms `F(QK) ≅ G(QK)` for the
complexes `K` in `P` that are natural in the maps of complexes. -/
def natIsoOfResolutions
    {B D : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [Category* D]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : DerivedCategory B ⥤ D)
    (e : ∀ K, P K → (F.obj (DerivedCategory.Q.obj K) ≅ G.obj (DerivedCategory.Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (DerivedCategory.Q.map f) ≫ (e L hL).hom =
        (e K hK).hom ≫ G.map (DerivedCategory.Q.map f)) : F ≅ G :=
  haveI h (X : DerivedCategory B) :
      IsIso ((natTransOfResolutions P hP F G (fun K hK ↦ (e K hK).hom) he).app X) := by
    rw [natTransOfResolutions_app]
    infer_instance
  haveI := NatIso.isIso_of_isIso_app
    (natTransOfResolutions P hP F G (fun K hK ↦ (e K hK).hom) he)
  asIso (natTransOfResolutions P hP F G (fun K hK ↦ (e K hK).hom) he)

end ModuleSystemRlimTensor
