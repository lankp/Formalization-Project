/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/ModuleRlimTensorLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleInverseLimitFunctor.MittagLefflerPrefix
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.Tactic
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.InverseLimit
public import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRightDerivedLimit
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleKFlatComparison.TensorModel
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Preliminaries.ModulesOnSites.Monoidal.LargeUniverse
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.HomotopyFiber
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor

/-!
# Functorial derived limits of derived tensor products

An inverse system `E` in `D(A)` lifts to an object of `D(ℕ, A)`. Tensoring this lift with
constant systems and applying the derived inverse-limit functor gives an exact functor of `K`.
Its value is a derived limit of the pointwise tensor products, with their induced transitions.

Here `D(ℕ, A)` is the derived category of compatible module systems over the constant ring
system, as in Stacks 091D, 091H and 091I. Stacks 0CQD supplies the canonical derived-limit
triangle.

## References

* [The Stacks Project, Tag 091J](https://stacks.math.columbia.edu/tag/091J)
* [The Stacks Project, Tag 091K](https://stacks.math.columbia.edu/tag/091K)
-/

namespace ModuleSystemRlimTensor

section Construction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Functor
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

attribute [local instance 2000] HasDerivedCategory.standard

universe u v

/-- A complex satisfying `P` resolving a chosen representative of `X`, supplied by `hP`. -/
public def resolutionComplex {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (X : DerivedCategory B) : CochainComplex B ℤ :=
  (hP (DerivedCategory.Q.objPreimage X)).choose

/-- The complex `resolutionComplex P hP X` satisfies `P`. -/
public theorem resolutionComplex_prop {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (X : DerivedCategory B) : P (resolutionComplex P hP X) :=
  (hP (DerivedCategory.Q.objPreimage X)).choose_spec.choose_spec.1

/-- The resolution of `X` by a complex satisfying `P` becomes an isomorphism in `D(B)`. -/
public def resolutionIso {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (X : DerivedCategory B) : DerivedCategory.Q.obj (resolutionComplex P hP X) ≅ X :=
  letI s : resolutionComplex P hP X ⟶ DerivedCategory.Q.objPreimage X :=
    (hP (DerivedCategory.Q.objPreimage X)).choose_spec.choose
  haveI : QuasiIso s := (hP (DerivedCategory.Q.objPreimage X)).choose_spec.choose_spec.2
  asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso X

/-- A family of maps on the complexes satisfying `P`, natural in chain maps between them, is
natural in all of the morphisms of `D(B)` between their images: a morphism of `D(B)` between
two such images is a fraction, and `P` resolves the complex in its denominator. -/
public theorem map_comp_eq_of_resolutions {B D : Type*} [Category* B] [Abelian B]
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

/-- A family of morphisms on a resolving class of complexes descends to a natural transformation
on all of `D(B)`.

If every cochain complex admits a quasi-isomorphism from one satisfying `P`, then a family of
morphisms `F (Q K) ⟶ G (Q K)` for `P K`, natural in chain maps between complexes satisfying `P`,
determines a natural transformation `F ⟶ G` of functors on all of `D(B)`: the component at `X` is
conjugated from the component at a resolution of `X` by the resolution isomorphism, and
well-definedness is naturality along the fractions of the localization. No invertibility of the
given family is assumed; see `natIsoOfResolutions` for the version producing an isomorphism. -/
public def natTransOfResolutions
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

/-- The components of `natTransOfResolutions` are conjugates of the given family by the resolution
isomorphisms. -/
public theorem natTransOfResolutions_app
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

/-- A family of isomorphisms on a resolving class of complexes descends to an isomorphism of
functors on all of `D(B)`: the underlying natural transformation is
`natTransOfResolutions`, whose components are isomorphisms because the given family is. -/
public def natIsoOfResolutions
    {B D : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [Category* D]
    (P : CochainComplex B ℤ → Prop)
    (hP : ∀ K, ∃ (L : CochainComplex B ℤ) (s : L ⟶ K), P L ∧ QuasiIso s)
    (F G : DerivedCategory B ⥤ D)
    (e : ∀ K, P K → (F.obj (DerivedCategory.Q.obj K) ≅ G.obj (DerivedCategory.Q.obj K)))
    (he : ∀ K L (hK : P K) (hL : P L) (f : K ⟶ L),
      F.map (DerivedCategory.Q.map f) ≫ (e L hL).hom =
        (e K hK).hom ≫ G.map (DerivedCategory.Q.map f)) : F ≅ G :=
  haveI h (X : DerivedCategory B) :
      IsIso ((natTransOfResolutions P hP F G (fun K hK => (e K hK).hom) he).app X) := by
    rw [natTransOfResolutions_app]
    infer_instance
  haveI := NatIso.isIso_of_isIso_app
    (natTransOfResolutions P hP F G (fun K hK => (e K hK).hom) he)
  asIso (natTransOfResolutions P hP F G (fun K hK => (e K hK).hom) he)

end
end Construction

section Exactness

@[expose] public noncomputable section

end

end Exactness

end ModuleSystemRlimTensor
