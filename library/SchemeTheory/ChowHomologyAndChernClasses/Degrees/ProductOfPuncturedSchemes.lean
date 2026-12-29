/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Degrees/ProductOfPuncturedSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.Degrees.ZeroCycleDegree
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Schemes.IdealSheafInclusion
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Zero cycles on products of punctured proper schemes

Work over the base situation `(S, δ)` of chapter 42 of the Stacks Project with vanishing
dimension function, the case `S = Spec(k)` for a field `k`. Let `X 1, …, X n` be proper over
`S`, let `P i : S ⟶ X i` be sections, let `Q i` be points of `X i` whose residue fields have
degree two over the base, and let `U i ⊆ X i` be the complement of `Q i`. The zero cycle of the
product point `P 1 × ⋯ × P n` is then not rationally equivalent to zero on
`U 1 ×_S ⋯ ×_S U n`; this is Stacks 05WK, whose hypotheses there are that the `X i` be smooth
projective geometrically irreducible curves and that the `P i` and `Q i` be a rational point and
a point of residue degree two on each.

The argument is the one of the Stacks Project. The product `Z = X 1 ×_S ⋯ ×_S X n` is proper
over `S`, so zero cycles on `Z` have a degree, and `U 1 ×_S ⋯ ×_S U n` is the open subscheme of
`Z` on which no coordinate is `Q i`. A point of `Z` outside that open subscheme has some
coordinate equal to `Q i`, so its residue field contains `κ(Q i)` and its degree over the base
is even, while the product point has degree one. If the product point were rationally equivalent
to zero on the open subscheme, the localization sequence of Stacks 02RX would make its prime
cycle on `Z` rationally equivalent to a cycle carried by the complement; the degree is constant
on rational equivalence classes, so one would be even.

## Main definitions

* `DCAG.Chow.overProd`, `DCAG.Chow.overProdπ` — the product over the base of a finite family
  of schemes over the base, and its projections.

## Main results

* `DCAG.Chow.property_piObj_hom` — a multiplicative morphism property stable under base change
  holds for the structure morphism of a finite product over the base.

## Implementation notes

The hypotheses of Stacks 05WK enter only through properness of the factors, the existence of the
sections `P i`, and the degrees of the residue fields of the `Q i`, so that is the generality in
which the statement is given: a smooth projective geometrically irreducible curve over a field
is proper over it, and a rational point and a point of residue degree two are exactly the data
`P i` and `Q i`. The base is a `DCAG.Chow.ChowSituation` with vanishing dimension function
rather than literally `Spec(k)`, as elsewhere in this directory; it instantiates to a field
through `DCAG.Chow.fieldChowSituation`.

The prime cycle of a point is supplied as a cycle together with the equation identifying its
coefficient function with `Function.locallyFinsuppWithin.single`, which is how
`DCAG.Chow.properPushforward_single` phrases the same thing.

## References

* [Stacks Project, Tag 05WK](https://stacks.math.columbia.edu/tag/05WK)
* [Stacks Project, Tag 05WL](https://stacks.math.columbia.edu/tag/05WL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Products over the base -/

/-- A morphism property which is multiplicative and stable under base change holds for the
structure morphism of a finite product in the category of schemes over a base. -/
theorem property_piObj_hom (W : MorphismProperty Scheme.{u}) [W.IsMultiplicative]
    [W.IsStableUnderBaseChange] {S : Scheme.{u}} {n : ℕ} (D : Fin n → Over S)
    (hD : ∀ i, W (D i).hom) : W (∏ᶜ D).hom := by
  induction n with
  | zero =>
      let c : Fan D := Fan.mk (Over.mk (𝟙 S)) fun i ↦ Fin.elim0 i
      have hc : IsLimit c :=
        { lift := fun t ↦ Over.homMk t.pt.hom
          fac := fun _ i ↦ Fin.elim0 i.as
          uniq := fun _ m _ ↦ by
            ext
            exact (Category.comp_id m.left).symm.trans m.w }
      exact (W.over_iso_iff ((limit.isLimit _).conePointUniqueUpToIso hc)).mpr (W.id_mem S)
  | succ n ih =>
      let T : Over S := ∏ᶜ fun i : Fin n ↦ D i.succ
      have hT : W T.hom := ih (fun i ↦ D i.succ) fun i ↦ hD i.succ
      let e : (∏ᶜ D) ≅ D 0 ⨯ T :=
        (limit.isLimit _).conePointUniqueUpToIso
          (extendFanIsLimit D (limit.isLimit _) (prodIsProd (D 0) T))
      refine (W.over_iso_iff e).mpr ?_
      rw [← (prod.snd : D 0 ⨯ T ⟶ T).w]
      exact W.comp_mem _ _
        (W.of_isPullback (Over.isPullback_of_binaryFan_isLimit
          (BinaryFan.mk prod.fst prod.snd) (prodIsProd (D 0) T)) (hD 0)) hT

/-- The product over the base of a finite family of schemes over the base. -/
def overProd {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S) : Over S :=
  ∏ᶜ fun i ↦ Over.mk (g i)

/-- The `i`-th projection of the product over the base. -/
def overProdπ {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S) (i : Fin n) :
    (overProd g).left ⟶ Y i :=
  (Pi.π (fun i ↦ Over.mk (g i)) i).left

/-- The projections of the product over the base are morphisms over the base. -/
theorem overProdπ_comp {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S)
    (i : Fin n) : overProdπ g i ≫ g i = (overProd g).hom :=
  (Pi.π (fun i ↦ Over.mk (g i)) i).w

/-- A morphism over the base into the product over the base is determined by its components. -/
theorem overProd_hom_ext {S T : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S)
    (a b : T ⟶ (overProd g).left) (hbase : a ≫ (overProd g).hom = b ≫ (overProd g).hom)
    (h : ∀ i, a ≫ overProdπ g i = b ≫ overProdπ g i) : a = b := by
  let a' : Over.mk (a ≫ (overProd g).hom) ⟶ overProd g := Over.homMk a
  let b' : Over.mk (a ≫ (overProd g).hom) ⟶ overProd g := Over.homMk b hbase.symm
  exact congrArg Over.Hom.left (Pi.hom_ext a' b' fun i ↦ by ext; exact h i)

/-- The product over the base of a finite family of proper morphisms is proper over the base. -/
instance isProper_overProd_hom {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ S) [∀ i, IsProper (g i)] : IsProper (overProd g).hom :=
  property_piObj_hom @IsProper _ fun i ↦ (inferInstance : IsProper (g i))

/-- The product over the base of a finite family of morphisms locally of finite type is locally
of finite type over the base. -/
instance locallyOfFiniteType_overProd_hom {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ S) [∀ i, LocallyOfFiniteType (g i)] :
    LocallyOfFiniteType (overProd g).hom :=
  property_piObj_hom @LocallyOfFiniteType _ fun i ↦ (inferInstance : LocallyOfFiniteType (g i))

end DCAG.Chow

end
