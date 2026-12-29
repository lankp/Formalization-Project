/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/OneDimensional/SmoothNormalizationPurelyInseparable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.NormalTFAE
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.Topology.Irreducible
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.ConstructionsOfSchemes.SigmaPoints
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.Varieties.Geometrically.QuasiCompactOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.Varieties.Geometrically.Regular
public import SchemeTheory.Varieties.Geometrically.RegularSmooth

/-!
# The normalization becomes smooth after a finite purely inseparable extension

Let `k` be a field and let `X` be a scheme of finite type over `k` of dimension at most one.
There is a finite purely inseparable extension `k'/k` such that the normalization of the base
change `X_{k'}` is *smooth* over `k'`. This is the first half of the construction of
[Stacks, Tag 0GK5]: its clause (1) (the extension), its clause (2) (the normalization) and the
smoothness of the normalization that the source establishes on the way to clause (5).

## Main results

* `smooth_of_isGeometricallyRegular`: a geometrically regular scheme locally of finite type over a
  field is smooth over that field.

## Implementation notes

**Only part of [Stacks, Tag 0GK5] is established.** The source produces a whole diagram: a
finite purely inseparable `k'/k` (clause 1), the normalization `ν` of `X_{k'}` (clause 2), an
open immersion `j` with dense image of the disjoint union of the irreducible components of the
normalization into a disjoint union of compactifications (clause 3), finite separable extensions
`k'_i/k'` (clause 4), and the compactified pieces smooth, projective and geometrically
irreducible of dimension at most one over `k'_i` (clause 5). What is proved here is clause (1)
and clause (2) together with smoothness of `ν` over `k'`, the step the source takes with
Properties, Lemma 28.12.6 and Lemma 33.12.6. Clauses (3), (4) and (5) are *not* established:
they need the compactification of [Stacks, Tag 0BXW] over each `k'_i` and the global-sections
lemmas [Stacks, Tag 0BUG] and [Stacks, Tag 0FD1], and the attribute records this restriction.

**The separatedness hypothesis of the source is not needed for this part** and is therefore
omitted, which makes the statement more general; it is used in the source only to construct the
compactification of clause (3).

The route is the source's own. [Stacks, Tag 0BXT]
(`AlgebraicGeometry.exists_isPurelyInseparable_isGeometricallyNormal_normalization`) produces
`k'` with the normalization geometrically normal over `k'`. Normality and regularity agree in
dimension at most one ([Stacks, Tag 0BX2],
`AlgebraicGeometry.isRegularLocalRing_stalk_of_isNormal`), and the test extensions in the
criterion `AlgebraicGeometry.geometricallyRegularAt_tfae` for geometric regularity may be taken
finite purely inseparable, for which the base change is a homeomorphism
(`AlgebraicGeometry.isHomeomorph_pullbackFst_specMap_algebraMap`) and so preserves the dimension
bound. Geometric regularity is pointwise smoothness by [Stacks, Tag 038X]
(`AlgebraicGeometry.isGeometricallyRegularAt_iff_smoothAt`), and the smooth locus being
everything is smoothness. The dimension bound passes from `X` to `X_{k'}` because the base change
along a purely inseparable extension is a homeomorphism, and from `X_{k'}` to its normalization
because the normalization morphism is finite, hence integral ([Stacks, Tag 0ECG],
`AlgebraicGeometry.topologicalKrullDim_le_of_isIntegralHom`).

## References

* [Stacks Project, Tag 0GK5](https://stacks.math.columbia.edu/tag/0GK5)
* [Stacks Project, Tag 0BXT](https://stacks.math.columbia.edu/tag/0BXT)
* [Stacks Project, Tag 0BX2](https://stacks.math.columbia.edu/tag/0BX2)
* [Stacks Project, Tag 038X](https://stacks.math.columbia.edu/tag/038X)
* [Stacks Project, Tag 0ECG](https://stacks.math.columbia.edu/tag/0ECG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **A geometrically regular scheme locally of finite type over a field is smooth over it.**
Geometric regularity at a point is smoothness at that point by [Stacks, Tag 038X], and a
morphism whose smooth locus is everything is smooth; the structure morphism is locally of finite
presentation because the base is Noetherian. -/
@[ega "IV 17.15.2" "partial",
  ega "IV 17.5.1" "b′⇒a, special case",
  sga "3 XI 1.2" "Proposition 1.2(i)"]
public theorem smooth_of_isGeometricallyRegular (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hf : IsGeometricallyRegular f) :
    Smooth f := by
  have _ : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  exact fun x _ => InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x
    ((isGeometricallyRegularAt_iff_smoothAt f x).mp (hf x))

end AlgebraicGeometry

end
