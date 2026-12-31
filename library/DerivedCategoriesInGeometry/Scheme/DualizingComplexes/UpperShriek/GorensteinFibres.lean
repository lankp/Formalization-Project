/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/GorensteinFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.CochainBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinCriteria
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinRingDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
import all Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible

/-!
# Gorenstein fibres and invertibility of the relative dualizing complex

Let `f : R → A` be a flat homomorphism of finite type of Noetherian rings.  The fibres `κ(q) ⊗_R A`
at the primes `q` of `R` are Gorenstein if and only if the relative dualizing complex `f^!(R)` is an
invertible object of `D(A)` ([Stacks, Tag 0E4C]).  For a homomorphism `R → k` to a field, the
complex `f^!(R) ⊗_A^L (k ⊗_R A)` is a dualizing complex of `k ⊗_R A`.

## Main results

* `Dualizing.isGorensteinRing_fiber_iff_isInvertible_upperShriekFunctor_unit`: the criterion for
  Gorenstein fibres.
* `Dualizing.isDualizingComplex_derivedExtensionScalars_upperShriekFunctor_unit_of_field`: the base
  change to a field.
* `Dualizing.isNoetherianRing_baseChange`: `R' ⊗_R A` is Noetherian if `R'` is.

## Implementation notes

The complex `f^!(R)` is formed with any polynomial presentation of `f`.  In the proof it is first
shown to be perfect, which can be tested on the derived fibres ([Stacks, Tag 068W]), and then
locally a shift of `A`, by the ranks of its derived fibres at the maximal ideals.

## References

* [Stacks Project, Tag 0E4C](https://stacks.math.columbia.edu/tag/0E4C)
* [Stacks Project, Tag 0BZW](https://stacks.math.columbia.edu/tag/0BZW)
* [Stacks Project, Tag 068W](https://stacks.math.columbia.edu/tag/068W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The relative dualizing complex `f^!(R)` of a polynomial presentation of `f : R → A`. -/
private abbrev relativeDualizing {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (p : PolynomialPresentation f) : DerivedCategory (ModuleCat.{u} A) :=
  p.upperShriekFunctor.{u, 0}.obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))

/-- If `X ⊗_A^L B ≅ Y`, then `X ⊗_A^L K ≅ Y ⊗_B^L K` for homomorphisms `A → B → K`. -/
private def derivedFibreIso {A B K : Type u} [CommRing A] [CommRing B] [CommRing K]
    (f : A →+* B) (g : B →+* K) (h : A →+* K) (hh : g.comp f = h)
    {X : DerivedCategory (ModuleCat.{u} A)} {Y : DerivedCategory (ModuleCat.{u} B)}
    (e : (totalDerivedExtensionScalars.{u, u, u} f).functor.obj X ≅ Y) :
    (totalDerivedExtensionScalars.{u, u, u} h).functor.obj X ≅
      (totalDerivedExtensionScalars.{u, u, u} g).functor.obj Y := by
  subst hh
  exact ((totalDerivedExtensionScalarsComp f g).app X).symm ≪≫
    (totalDerivedExtensionScalars.{u, u, u} g).functor.mapIso e

/-- **The base change of an algebra of finite type to a Noetherian ring is Noetherian.** -/
theorem isNoetherianRing_baseChange {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (R' : Type u) [CommRing R'] [IsNoetherianRing R'] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A)) :
    IsNoetherianRing (TensorProduct R R' A) :=
  have : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp p.finiteType
  Algebra.FiniteType.isNoetherianRing R' (TensorProduct R R' A)

/-- The base change of the relative dualizing complex of a flat homomorphism, for the canonical
derived tensor product. -/
private theorem nonempty_iso_relativeDualizing_baseChange {R A : Type u} [CommRing R]
    [CommRing A] [IsNoetherianRing R] [Algebra R A] (R' : Type u) [CommRing R'] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A))
    (hflat : (algebraMap R A).Flat) :
    Nonempty ((totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight :
            A →ₐ[R] TensorProduct R R' A).toRingHom).functor.obj (relativeDualizing p) ≅
        relativeDualizing (p.baseChange (R' := R'))) :=
  relativeDualizingComplexBaseChange_of_flatAlgebra p hflat _
    (totalDerivedExtensionScalars.{u, u, u} _).comparison
    (totalDerivedExtensionScalars.{u, u, u} _).isLeftDerived

/-- The relative dualizing complex of the base change of `R → A` to a field `R'` is a dualizing
complex. -/
private theorem isDualizingComplex_relativeDualizing_baseChange {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (R' : Type u) [Field R'] [Algebra R R']
    [IsNoetherianRing (TensorProduct R R' A)] (p : PolynomialPresentation (algebraMap R A)) :
    IsDualizingComplex (relativeDualizing (p.baseChange (R' := R'))) :=
  PolynomialPresentation.upperShriekFunctor_isDualizingComplex _ _
    (IsRegularLocalRing.isGorensteinLocalRing R')

/-- **The base change of the relative dualizing complex to a field is a dualizing complex**:
`f^!(R) ⊗_A^L (k ⊗_R A)` is a dualizing complex of `k ⊗_R A` for a flat homomorphism `f : R → A` of
finite type of Noetherian rings and a field `k` over `R`.  See also [Stacks, Tag 0BZW], part (2). -/
theorem isDualizingComplex_derivedExtensionScalars_upperShriekFunctor_unit_of_field
    {R A : Type u} [CommRing R] [CommRing A] [IsNoetherianRing R]
    [Algebra R A] (k : Type u) [Field k] [Algebra R k]
    (p : PolynomialPresentation (algebraMap R A)) (hflat : (algebraMap R A).Flat) :
    letI : IsNoetherianRing (TensorProduct R k A) := isNoetherianRing_baseChange k p
    IsDualizingComplex
      ((totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight :
            A →ₐ[R] TensorProduct R k A).toRingHom).functor.obj
        (p.upperShriekFunctor.{u, 0}.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))) := by
  let : IsNoetherianRing (TensorProduct R k A) := isNoetherianRing_baseChange k p
  exact isDualizingComplex_of_iso
    (nonempty_iso_relativeDualizing_baseChange k p hflat).some.symm
    (isDualizingComplex_relativeDualizing_baseChange k p)

/-- For a prime `m` of `A` over `q ⊆ R`, the homomorphism `A → κ(m)` factors through the fibre
`κ(q) ⊗_R A`. -/
private theorem exists_ringHom_fiber_residueField {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (m : Ideal A) [m.IsPrime] (q : Ideal R) [q.IsPrime]
    (hq : q = m.comap (algebraMap R A)) :
    ∃ ψ : q.Fiber A →+* m.ResidueField, ψ.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[R] q.Fiber A).toRingHom =
      algebraMap A m.ResidueField := by
  let : Algebra R m.ResidueField :=
    ((algebraMap A m.ResidueField).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A m.ResidueField := .of_algebraMap_eq' rfl
  let : Algebra q.ResidueField m.ResidueField :=
    (Ideal.ResidueField.map q m (algebraMap R A) hq).toAlgebra
  have : IsScalarTower R q.ResidueField m.ResidueField :=
    .of_algebraMap_eq fun r ↦
      (Ideal.ResidueField.map_algebraMap q m (algebraMap R A) hq r).symm
  exact ⟨(AlgHom.liftEquiv R q.ResidueField A m.ResidueField
    (IsScalarTower.toAlgHom R A m.ResidueField)).toRingHom, congrArg AlgHom.toRingHom
      ((AlgHom.liftEquiv R q.ResidueField A m.ResidueField).left_inv
        (IsScalarTower.toAlgHom R A m.ResidueField))⟩

/-- If the fibres of `f` are Gorenstein, then the derived fibre `f^!(R) ⊗_A^L κ(m)` at a maximal
ideal `m` has cohomology of dimension one in one degree and zero in all others, in particular in all
low degrees. -/
private theorem exists_finrank_derivedFibre_relativeDualizing {R A : Type u} [CommRing R]
    [CommRing A] [IsNoetherianRing R] [Algebra R A]
    (p : PolynomialPresentation (algebraMap R A)) (hflat : (algebraMap R A).Flat)
    (hGor : ∀ (q : Ideal R) [q.IsPrime], letI := isNoetherianRing_baseChange q.ResidueField p
      IsGorensteinRing (q.Fiber A))
    (m : Ideal A) [m.IsMaximal] :
    ∃ n a : ℤ,
      (∀ i : ℤ, Module.finrank m.ResidueField
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.ResidueField) i).obj
            ((totalDerivedExtensionScalars.{u, u, u}
              (algebraMap A m.ResidueField)).functor.obj (relativeDualizing p))) =
        if i = n then 1 else 0) ∧
      ∀ i : ℤ, i < a → IsZero
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.ResidueField) i).obj
          ((totalDerivedExtensionScalars.{u, u, u}
            (algebraMap A m.ResidueField)).functor.obj (relativeDualizing p))) := by
  let q : Ideal R := m.comap (algebraMap R A)
  have : q.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨ψ, hψ⟩ := exists_ringHom_fiber_residueField m q rfl
  have : IsNoetherianRing (q.Fiber A) := isNoetherianRing_baseChange q.ResidueField p
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (q.Fiber A)).choose
  have hInvFibre : MonoidalCategory.IsInvertible
      (relativeDualizing (p.baseChange (R' := q.ResidueField))) :=
    (isGorensteinRing_iff_isInvertible_canonical _
      (isDualizingComplex_relativeDualizing_baseChange q.ResidueField p)).mp (hGor q)
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    m.ResidueField).choose
  have hInv := DerivedCategory.Invertible.isInvertible_derivedExtensionScalars ψ _ hInvFibre
  obtain ⟨e₀⟩ := nonempty_iso_relativeDualizing_baseChange q.ResidueField p hflat
  let e := derivedFibreIso
    (Algebra.TensorProduct.includeRight : A →ₐ[R] q.Fiber A).toRingHom ψ
    (algebraMap A m.ResidueField) hψ e₀
  obtain ⟨n, hn⟩ :=
    DerivedCategory.Invertible.exists_finrank_homology_eq_ite_of_isInvertible_field
      m.ResidueField _ hInv
  obtain ⟨a, b, hvan, -⟩ :=
    ((DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit _).2 hInv).2.1
  refine ⟨n, a, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [LinearEquiv.finrank_eq ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} m.ResidueField) i).mapIso e).toLinearEquiv]
    exact hn i
  · exact (hvan i fun h ↦ hi.not_ge h.1).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.ResidueField) i).mapIso e)

open DCAG.Perfect in
/-- If the derived fibres of `f^!(R)` at the maximal ideals of `A` have no cohomology in low
degrees, then `f^!(R)` is perfect. -/
private theorem isPerfect_relativeDualizing {R A : Type u} [CommRing R] [CommRing A]
    [IsNoetherianRing R] [IsNoetherianRing A] [Algebra R A]
    (p : PolynomialPresentation (algebraMap R A)) (hflat : (algebraMap R A).Flat)
    (hvan : ∀ m : MaximalSpectrum A, ∃ a : ℤ, ∀ i : ℤ, i < a → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.asIdeal.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap A m.asIdeal.ResidueField)).functor.obj (relativeDualizing p)))) :
    DCAG.Perfect.IsPerfect (relativeDualizing p) := by
  have hbdd := p.upperShriekFunctor_unit_derivedCategoryBBounded.{u, 0}
    (p.isPerfectModule_of_flat hflat)
  let eU : p.upperShriekFunctor.{u, 0}.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          (ModuleCat.of R (ULift.{0} R))) ≅ relativeDualizing p :=
    p.upperShriekFunctor.{u, 0}.mapIso
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso
        (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toModuleIso)
  have hPC : DCAG.PseudoCoherence.IsPseudoCoherent (relativeDualizing p) :=
    (isPseudoCoherent_of_derivedCategoryBMinus.{u, 0} ⟨hbdd.1.2, hbdd.2⟩).ofIso eU
  have hGE : ∃ n : ℤ, (relativeDualizing p).IsGE n := by
    obtain ⟨n, hn⟩ := (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).1 hbdd.1.1
    exact ⟨n, Triangulated.TStructure.isGE_of_iso DerivedCategory.TStructure.t eU n⟩
  have H := isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria.{u, u}
    (relativeDualizing p) hPC
  exact (H.2.2.2.2 hGE).mpr (H.2.1.mpr (H.2.2.2.1.mpr hvan))

/-- **The fibres of a flat homomorphism `f : R → A` of finite type of Noetherian rings are
Gorenstein if and only if its relative dualizing complex `f^!(R)` is an invertible object of
`D(A)`.** -/
@[stacks 0E4C]
theorem isGorensteinRing_fiber_iff_isInvertible_upperShriekFunctor_unit
    {R A : Type u} [CommRing R] [CommRing A] [IsNoetherianRing R] [IsNoetherianRing A]
    [Algebra R A] [Module.Flat R A] (p : PolynomialPresentation (algebraMap R A)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
    (∀ (q : Ideal R) [q.IsPrime], letI := isNoetherianRing_baseChange q.ResidueField p
        IsGorensteinRing (q.Fiber A)) ↔
      MonoidalCategory.IsInvertible
        (p.upperShriekFunctor.{u, 0}.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory A).choose
  have hflat : (algebraMap R A).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  constructor
  · intro hGor
    have hfibre := fun m : MaximalSpectrum A ↦
      have := m.isMaximal
      exists_finrank_derivedFibre_relativeDualizing p hflat hGor m.asIdeal
    refine (DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit _).1.mpr
      (DerivedCategory.Invertible.isLocallyShiftedUnit_of_isPerfect_of_maximalFibre_finrank _
        (isPerfect_relativeDualizing p hflat
          (fun m ↦ ⟨(hfibre m).choose_spec.choose, (hfibre m).choose_spec.choose_spec.2⟩))
        fun m hm ↦ ?_)
    obtain ⟨n, a, hn, -⟩ := hfibre ⟨m, hm⟩
    exact ⟨n, hn⟩
  · intro hInv q _
    have : IsNoetherianRing (q.Fiber A) := isNoetherianRing_baseChange q.ResidueField p
    let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (q.Fiber A)).choose
    have hInvX := DerivedCategory.Invertible.isInvertible_derivedExtensionScalars
      (Algebra.TensorProduct.includeRight : A →ₐ[R] q.Fiber A).toRingHom _ hInv
    obtain ⟨e₀⟩ := nonempty_iso_relativeDualizing_baseChange q.ResidueField p hflat
    exact (isGorensteinRing_iff_isInvertible_canonical _
      (isDualizingComplex_relativeDualizing_baseChange q.ResidueField p)).mpr
      (isInvertible_of_iso e₀ hInvX)

end Dualizing

end
