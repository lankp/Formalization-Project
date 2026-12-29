/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/Differentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Divisors.Immersion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Germ
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import Preliminaries.CommutativeAlgebra.CechAcyclicity
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import SchemeTheory.MorphismsOfSchemes.ConormalSequenceSplit.Basic
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.MorphismsOfSchemes.Unramified.Differentials
public import Mathlib.RingTheory.Smooth.Kaehler
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas

/-!
# The sheaf of relative differentials of a group scheme

Let `G` be a group scheme over a scheme `S` with structure morphism `f : G ⟶ S`,
multiplication `m` and identity section `e`.  The sheaf of relative differentials of `G` over
`S` is pulled back from the base: there are canonical isomorphisms
`Ω_{G/S} ≅ f^*𝒞_{S/G} ≅ f^*e^*Ω_{G/S}`, where `𝒞_{S/G}` is the conormal sheaf of `e`.  Over a
field the pulled-back factor is a vector space, so `Ω_{G/S}` is a free module.

## Main definitions

* `AlgebraicGeometry.GroupSchemeDifferentials.mul`,
  `AlgebraicGeometry.GroupSchemeDifferentials.identity` and
  `AlgebraicGeometry.GroupSchemeDifferentials.unitSection` are the multiplication, the identity
  section and the morphism `(e ∘ f, 1) : G ⟶ G ×_S G`, read off the group object structure of
  `Over.mk f`.
* `AlgebraicGeometry.GroupSchemeDifferentials.shearIso` is the shearing automorphism
  `(g, h) ↦ (m(g, h), h)` of `G ×_S G` over `G`.
* `AlgebraicGeometry.GroupSchemeDifferentials.shearDifferentialsIso` is the resulting
  identification `m^*Ω_{G/S} ≅ pr₀^*Ω_{G/S}`.
* `AlgebraicGeometry.GroupSchemeDifferentials.conormalIsoPullbackIdentity` is the isomorphism
  `𝒞_{S/G} ≅ e^*Ω_{G/S}` given by the first arrow of the conormal sequence of `e`.

## Main results

* `AlgebraicGeometry.GroupSchemeDifferentials.isPullback_mul`: multiplication and the second
  projection exhibit `G ×_S G` as a fibre product of `f` with itself.
* `AlgebraicGeometry.GroupSchemeDifferentials.relativeDifferentialsIsoPullbackIdentity`: their
  composite `Ω_{G/S} ≅ f^*e^*Ω_{G/S}`.

## References

* [Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I)
* [BookAV, Proposition 3.15]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.GroupSchemeDifferentials

open AlgebraicGeometry.Scheme.Hom

variable {S G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)]

/-- The multiplication of a group scheme as a morphism of schemes `G ×_S G ⟶ G`. -/
noncomputable def mul : pullback f f ⟶ G := (μ[Over.mk f]).left

/-- The identity section of a group scheme as a morphism of schemes `S ⟶ G`. -/
noncomputable def identity : S ⟶ G := (η[Over.mk f]).left

/-- The identity section is a section of the structure morphism. -/
@[simp]
lemma identity_comp : identity f ≫ f = 𝟙 S := (η[Over.mk f]).w

/-- Multiplication is a morphism over `S`, written against the second projection. -/
lemma mul_comp : mul f ≫ f = pullback.snd f f ≫ f := by
  have hw := (μ[Over.mk f]).w
  simp only [Over.tensorObj_hom, Over.mk_hom] at hw
  rw [show mul f = (μ[Over.mk f]).left from rfl, hw, pullback.condition]

/-- **The shearing automorphism** `(g, h) ↦ (m(g, h), h)` of `G ×_S G`, as an automorphism of
`(Over.mk f) ⊗ (Over.mk f)` in the category of schemes over `S`.  Its inverse is
`(g, h) ↦ (g h⁻¹, h)`. -/
@[sga "3 VIA 0.1" "partial"]
noncomputable def shearIso : (Over.mk f ⊗ Over.mk f) ≅ (Over.mk f ⊗ Over.mk f) where
  hom := lift μ[Over.mk f] (snd _ _)
  inv := lift (fst _ _ / snd _ _) (snd _ _)
  hom_inv_id := by apply hom_ext <;> simp [GrpObj.comp_div, MonObj.mul_eq_mul]
  inv_hom_id := by apply hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_eq_mul]

/-- **Multiplication and the second projection exhibit `G ×_S G` as a fibre product of `f` with
itself.** -/
@[sga "3 VIA 0.1" "partial"]
lemma isPullback_mul : IsPullback (mul f) (pullback.snd f f) f f := by
  refine IsPullback.of_iso_pullback ⟨mul_comp f⟩ ((Over.forget S).mapIso (shearIso f)) ?_ ?_
  · change ((shearIso f).hom ≫ fst (Over.mk f) (Over.mk f)).left = _
    simp [shearIso, mul]
  · change ((shearIso f).hom ≫ snd (Over.mk f) (Over.mk f)).left = _
    simp [shearIso]

/-- The morphism `(e ∘ f, 1) : G ⟶ G ×_S G`. -/
noncomputable def unitSection : G ⟶ pullback f f :=
  (lift (toUnit (Over.mk f) ≫ η[Over.mk f]) (𝟙 (Over.mk f))).left

/-- The composite of `(e ∘ f, 1)` with multiplication is the identity. -/
@[simp]
lemma unitSection_mul : unitSection f ≫ mul f = 𝟙 G := by
  change (lift (toUnit (Over.mk f) ≫ η[Over.mk f]) (𝟙 (Over.mk f)) ≫ μ[Over.mk f]).left = _
  rw [MonObj.lift_comp_one_left]
  rfl

/-- The first component of `(e ∘ f, 1)` is `e ∘ f`. -/
@[simp]
lemma unitSection_fst : unitSection f ≫ pullback.fst f f = f ≫ identity f := by
  change (lift (toUnit (Over.mk f) ≫ η[Over.mk f]) (𝟙 (Over.mk f)) ≫ fst _ _).left = _
  simp [identity]

/-- **The shearing comparison on relative differentials**, `m^*Ω_{G/S} ≅ pr₀^*Ω_{G/S}`.  Both
sides are identified with `Ω_{(G ×_S G)/G}` by the base change isomorphism of
[Stacks, Tag 01V0], applied to the cartesian square of `isPullback_mul` and to the standard
pullback square. -/
noncomputable def shearDifferentialsIso :
    (Scheme.Modules.pullback (mul f)).obj (relativeDifferentials f) ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj (relativeDifferentials f) :=
  haveI : IsIso (relativeDifferentialsMap (mul f) f (pullback.snd f f) f (isPullback_mul f).w) :=
    isIso_relativeDifferentialsMap_of_isPullback (mul f) (pullback.snd f f) f f (isPullback_mul f)
  haveI : IsIso (relativeDifferentialsMap (pullback.fst f f) f (pullback.snd f f) f
      (IsPullback.of_hasPullback f f).w) :=
    isIso_relativeDifferentialsMap_of_isPullback (pullback.fst f f) (pullback.snd f f) f f
      (IsPullback.of_hasPullback f f)
  (asIso (relativeDifferentialsMap (mul f) f (pullback.snd f f) f (isPullback_mul f).w)).trans
    (asIso (relativeDifferentialsMap (pullback.fst f f) f (pullback.snd f f) f
      (IsPullback.of_hasPullback f f).w)).symm

/-- **The canonical isomorphism `Ω_{G/S} ≅ f^*e^*Ω_{G/S}`.**  The sheaf of relative
differentials of a group scheme is the inverse image of its restriction along the identity
section. -/
@[stacks 047I "the composite Ω_{G/S} ≅ f^*e^*Ω_{G/S} of the chain of isomorphisms",
  sga "3 II 4.11.4" "(a)"]
noncomputable def relativeDifferentialsIsoPullbackIdentity :
    relativeDifferentials f ≅
      (Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback (identity f)).obj (relativeDifferentials f)) :=
  ((Scheme.Modules.pullbackId G).app (relativeDifferentials f)).symm ≪≫
  (Scheme.Modules.pullbackCongr (unitSection_mul f).symm).app (relativeDifferentials f) ≪≫
  ((Scheme.Modules.pullbackComp (unitSection f) (mul f)).app (relativeDifferentials f)).symm ≪≫
  (Scheme.Modules.pullback (unitSection f)).mapIso (shearDifferentialsIso f) ≪≫
  (Scheme.Modules.pullbackComp (unitSection f) (pullback.fst f f)).app
    (relativeDifferentials f) ≪≫
  (Scheme.Modules.pullbackCongr (unitSection_fst f)).app (relativeDifferentials f) ≪≫
  ((Scheme.Modules.pullbackComp f (identity f)).app (relativeDifferentials f)).symm

/-- The identity section of a group scheme is an immersion. -/
@[ega "IV 16.2.3" "special case"]
instance isImmersion_identity : IsImmersion (identity f) :=
  DCAG.ConormalSequenceSplit.isImmersion_of_section f (identity f) (identity_comp f)

end AlgebraicGeometry.GroupSchemeDifferentials

end
