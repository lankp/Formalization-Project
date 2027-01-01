/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/QuasicoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.Coherence
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian

/-!
# The cohomology of a pseudo-coherent complex is quasi-coherent

Let `X` be a scheme and `E` an `m`-pseudo-coherent object of `D(𝒪_X)`. Then `Hⁱ(E)` is
quasi-coherent for `i > m`. So a pseudo-coherent object is in `D_QCoh(𝒪_X)`.

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_of_isStrictlyPerfect`
* `AlgebraicGeometry.isQuasicoherent_homology_of_isPseudoCoherentFrom`

## References

* [Stacks Project, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u d

/-- A direct summand of a finite free `𝒪_X`-module on a scheme is quasi-coherent. -/
private lemma isQuasicoherent_of_isDirectSummandOfFiniteFree (X : Scheme.{u})
    {M : StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace}
    (hM : StrictlyPerfect.IsDirectSummandOfFiniteFree M) : M.IsQuasicoherent := by
  obtain ⟨n, ⟨r⟩⟩ := (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract M).1 hM
  have h : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))).IsQuasicoherent :=
    inferInstance
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_retract r
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (StrictlyPerfect.finiteFreeIsoFree X.toRingedSpace n).symm h)

/-- The cohomology of a strictly perfect complex on a scheme is quasi-coherent. -/
public lemma isQuasicoherent_homology_of_isStrictlyPerfect (X : Scheme.{u})
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ)
    (hK : StrictlyPerfect.IsStrictlyPerfect K) (i : ℤ) : (K.homology i).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_homology K i
    fun m ↦ isQuasicoherent_of_isDirectSummandOfFiniteFree X (hK.directSummand m)

/-- The cohomology of the restriction of a complex to an open subspace is the restriction of its
cohomology. -/
private def restrictComplexHomologyIso (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X) ℤ) (i : ℤ)
    [HomologicalComplex.HasHomology K i]
    [HomologicalComplex.HasHomology (RingedSpace.restrictComplex K U) i] :
    (RingedSpace.restrictComplex K U).homology i ≅
      (RingedSpace.restrictModules X U).obj (K.homology i) :=
  letI : (RingedSpace.restrictModules.{u, u} X U).PreservesHomology :=
    RingedSpace.restrictModules_preservesHomology X U
  (K.sc i).mapHomologyIso (RingedSpace.restrictModules X U)

/-- The cohomology of the restriction of a complex to an open subscheme is the restriction of its
cohomology. -/
private def restrictComplexHomologyIsoRestrictFunctor (X : Scheme.{u}) (U : X.Opens)
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ) (i : ℤ) :
    (RingedSpace.restrictComplex K U).homology i ≅
      (Scheme.Modules.restrictFunctor U.ι).obj (K.homology i) :=
  restrictComplexHomologyIso X.toRingedSpace U K i ≪≫
    (RingedSpace.restrictModulesIsoRestrictFunctor X U).app (K.homology i)

/-- If `E` is represented by `K`, the cohomology of `K` is that of `E`. -/
private def homologyIsoOfIso (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)]
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ)
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace))
    (e : (DerivedCategory.Q).obj K ≅ E) (i : ℤ) :
    K.homology i ≅ ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).obj E) :=
  ((DerivedCategory.homologyFunctorFactors
    (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e

/-- Let `E` be an `m`-pseudo-coherent object of `D(𝒪_X)`. Then `Hⁱ(E)` is quasi-coherent for
`i > m`. -/
public theorem isQuasicoherent_homology_of_isPseudoCoherentFrom (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)]
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)) (m i : ℤ)
    (hE : RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E m) (hi : m < i) :
    ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).obj E).IsQuasicoherent := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  choose U hxU P hP α hα _ using hK
  let W : X → X.Opens := fun x ↦ U x
  have hcover : ⨆ x : X, W x = ⊤ := by
    refine SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    simpa only [Opens.mem_iSup] using ⟨x, hxU x⟩
  have hKq : (K.homology i).IsQuasicoherent := by
    refine DCAG.Modules.isQuasicoherent_of_restrict (K.homology i) W hcover fun x ↦ ?_
    have hlocal : ((RingedSpace.restrictComplex K (U x)).homology i).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent
        (StrictlyPerfect.structureSheafOfRings
          (X.toRingedSpace.restrict (U x).isOpenEmbedding))).prop_of_iso
        (@asIso _ _ _ _ (HomologicalComplex.homologyMap (α x) i) (hα x i hi))
        (isQuasicoherent_homology_of_isStrictlyPerfect (W x).toScheme (P x) (hP x) i)
    exact (SheafOfModules.isQuasicoherent ((W x).sheafRestrict.obj X.ringCatSheaf)).prop_of_iso
      (restrictComplexHomologyIsoRestrictFunctor X (U x) K i) hlocal
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (homologyIsoOfIso X K E e i) hKq

/-- A pseudo-coherent object of `D(𝒪_X)` on a scheme is in `D_QCoh(𝒪_X)`. -/
@[stacks 08E5 "for a pseudo-coherent object"]
public theorem isQuasicoherentDerived_of_isPseudoCoherent (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)]
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace))
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent
        (StrictlyPerfect.structureSheafOfRings X.toRingedSpace)) E := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  change ∀ i : ℤ, ((DerivedCategory.homologyFunctor
    (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) i).obj E).IsQuasicoherent
  exact fun i ↦ isQuasicoherent_homology_of_isPseudoCoherentFrom X E (i - 1) i
    ⟨K, hK (i - 1), ⟨e⟩⟩ (by lia)

end AlgebraicGeometry

end
