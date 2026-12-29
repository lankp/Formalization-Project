/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Regular.RegularSequence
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
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.GroupAction.Ring
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange
public import Preliminaries.Topology.Dimension.Equidimensional
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Duality for a proper Cohen--Macaulay scheme over a field

Let `X` be a proper scheme over a field `k`, with structure morphism `f : X ⟶ Spec k`, which is
Cohen--Macaulay and equidimensional of dimension `d`. Let `ω_X^• = a(𝒪_{Spec k})` be its
dualizing complex and `ω_X = H^{-d}(ω_X^•)` its dualizing module, as in [Stacks, Tag 0FVV]
(`DCAG.Duality.relativeDualizingComplex`, `DCAG.Duality.relativeDualizingModule`).
[Stacks, Tag 0FVZ] says:

1. `ω_X` is a dualizing module on `X` in the sense of [Stacks, Section 0AWH];
2. `ω_X` is a coherent Cohen--Macaulay module whose support is `X`;
3. there are functorial isomorphisms `Ext^i_X(K, ω_X[d]) = Hom_k(H^{-i}(X, K), k)`, compatible with
   shifts and distinguished triangles, for `K ∈ D_QCoh(𝒪_X)`;
4. there are functorial isomorphisms `Ext^{d - i}(F, ω_X) = Hom_k(H^i(X, F), k)` for `F`
   quasi-coherent.

## Main results

* `DCAG.Duality.isZero_homology_relativeDualizingComplex_of_ne_of_isProper` — the cohomology of
  `ω_X^•` is concentrated in degree `-d`.
* `DCAG.Duality.relativeDualizingComplexIsoShiftOfIsProper` — `ω_X^• ≅ ω_X[d]`.

## Implementation notes

The proof is the source's. Since `X` is equidimensional, every irreducible component has
dimension `d = dim X`, so by part (2) of [Stacks, Tag 0FVV] the support of `ω_X = H^{-d}(ω_X^•)`
is all of `X`. Since `X` is Cohen--Macaulay, at every point `x` the stalks of the cohomology
sheaves of `ω_X^•` are concentrated in a single degree ([Stacks, Tag 0AWT], clause (2),
`DCAG.Duality.isCohenMacaulayLocalRing_stalk_iff_stalkwise`); that degree is `-d` because the
stalk of `H^{-d}(ω_X^•)` at `x` is nonzero. Hence `H^i(ω_X^•) = 0` for `i ≠ -d` and
`ω_X^• = ω_X[d]`. Part (1) is then the definition of a dualizing module
(`DCAG.Duality.IsDualizingModuleOf`), part (2) is [Stacks, Tag 0AWT]'s Cohen--Macaulayness of
the concentrated cohomology sheaf (`DCAG.Duality.sheafIsCohenMacaulay_homology_of_concentrated`)
with coherence from [Stacks, Tag 0FVV], and parts (3) and (4) are part (5) of [Stacks, Tag 0FVV]
(`DCAG.Duality.dualityEquiv`) transported along `ω_X^• ≅ ω_X[d]`, using
`Ext^{d-i}(F, ω_X) = Ext^{-i}(F[0], ω_X[d])` and `H^{-(-i)}(X, F[0]) = H^i(X, F)` for part (4).

`ω_X[d]` is written literally as `((DerivedCategory.singleFunctor X.Modules 0).obj ω_X)⟦d⟧`, and
`Ext^{d-i}(F, ω_X)` is `CategoryTheory.Abelian.zExt F ω_X (d - i)`, the `ℤ`-graded `Ext` of
[Stacks, Tag 06XQ]. "Equidimensional of dimension `d`" is `TopologicalSpace.Equidimensional X`
([Stacks, Tag 0058]) together with `topologicalKrullDim X = d`. The derived categories are those of
[Stacks, Tag 0FVV] in the base, at which `ω_X^•` is defined.

## References

* [Stacks Project, Tag 0FVZ](https://stacks.math.columbia.edu/tag/0FVZ)
* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
* [Stacks Project, Tag 0AWT](https://stacks.math.columbia.edu/tag/0AWT)
* [Stacks Project, Section 0AWH](https://stacks.math.columbia.edu/tag/0AWH)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.DerivedHom.HomModuleBaseChange (postcompLinearEquiv)

universe u

/-- **On an equidimensional space every irreducible component has the dimension of the space.**
The dimension of a space is the supremum of the dimensions of its irreducible components, and on
an equidimensional space these are all equal. -/
@[ega "0 14.1.3"]
theorem TopologicalSpace.Equidimensional.topologicalKrullDim_eq_of_mem_irreducibleComponents
    {T : Type*} [TopologicalSpace T] (h : TopologicalSpace.Equidimensional T) {C : Set T}
    (hC : C ∈ irreducibleComponents T) :
    topologicalKrullDim C = topologicalKrullDim T := by
  rw [AlgebraicGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents T]
  exact le_antisymm (le_iSup₂_of_le C hC le_rfl) (iSup₂_le fun W hW => (h W hW C hC).le)

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- The relative dualizing complex `ω_X^• = a(𝒪_{Spec k})` of `f : X ⟶ Spec k`. -/
local notation "ωX" =>
  relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))

/-- The relative dualizing module `ω_X = H^{-dim X}(ω_X^•)` of `f : X ⟶ Spec k`. -/
local notation "ωM" =>
  relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))

/-- On an equidimensional proper scheme over a field the dualizing module `ω_X` has full support:
by part (2) of [Stacks, Tag 0FVV] its support is the union of the irreducible components of
dimension `dim X`, which are all of them. -/
theorem supp_relativeDualizingModule_eq_univ_of_isProper
    (hequi : TopologicalSpace.Equidimensional X) :
    _root_.SheafOfModules.supp ωM = Set.univ := by
  rw [(relativeDualizingModule_of_isProper f).2.2]
  have : {C ∈ irreducibleComponents X | topologicalKrullDim C = topologicalKrullDim X} =
      irreducibleComponents X :=
    Set.sep_eq_self_iff_mem_true.mpr fun C hC =>
      hequi.topologicalKrullDim_eq_of_mem_irreducibleComponents hC
  rw [this, sUnion_irreducibleComponents]

/-- The stalks of `ω_X` are nontrivial when `X` is equidimensional, since `ω_X` has full support. -/
private theorem nontrivial_stalk_relativeDualizingModule
    (hequi : TopologicalSpace.Equidimensional X) (y : X) : Nontrivial ((ωM).presheaf.stalk y) :=
  (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ y).mp
    (supp_relativeDualizingModule_eq_univ_of_isProper f hequi ▸ Set.mem_univ y)

/-- On a Cohen--Macaulay equidimensional proper scheme over a field the cohomology sheaves of
`ω_X^•` vanish outside degree `-dim X`: at every point the stalks are concentrated in one degree
([Stacks, Tag 0AWT], clause (2)), and that degree is `-dim X` because `ω_X = H^{-dim X}(ω_X^•)` has
full support. -/
theorem isZero_homology_relativeDualizingComplex_of_ne_of_isProper
    (hCM : AlgebraicGeometry.IsCohenMacaulay X) (hequi : TopologicalSpace.Equidimensional X)
    (j : ℤ) (hj : j ≠ -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj (ωX).obj) := by
  let := LocallyOfFiniteType.isLocallyNoetherian f
  have hK := isDualizingComplex_relativeDualizingComplex_of_isProper f
  refine (AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj
    X.ringCatSheaf _).mpr fun y => ModuleCat.isZero_iff_subsingleton.mpr ?_
  obtain ⟨-, hCMx⟩ := ((AlgebraicGeometry.isCohenMacaulay_tfae_stalk X).out 1 2).mp hCM
  obtain ⟨_, hy⟩ := hCMx y
  obtain ⟨n, hn⟩ := (isCohenMacaulayLocalRing_stalk_iff_stalkwise _ hK y).mp hy
  have hnt := nontrivial_stalk_relativeDualizingModule f hequi y
  have hn0 : n = -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ) := by
    by_contra hne
    exact not_subsingleton_iff_nontrivial.mpr hnt (hn _ (Ne.symm hne))
  subst hn0
  exact hn j hj

/-- `-dim X = -d` for `X` of dimension `d`, in the form in which `ω_X = H^{-dim X}(ω_X^•)` is
defined. -/
theorem neg_toNat_getD_topologicalKrullDim_eq {d : ℕ} (hd : topologicalKrullDim X = d) :
    -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ) = -(d : ℤ) := by
  rw [hd]
  rfl

/-- **`ω_X^• = ω_X[d]`.** On a proper scheme over a field which is Cohen--Macaulay and
equidimensional of dimension `d`, the dualizing complex `ω_X^•` is the dualizing module `ω_X`
placed in degree `-d`, i.e. shifted by `d`. -/
def relativeDualizingComplexIsoShiftOfIsProper (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X) (d : ℕ) (hd : topologicalKrullDim X = d) :
    (ωX).obj ≅ ((DerivedCategory.singleFunctor X.Modules 0).obj ωM)⟦(d : ℤ)⟧ :=
  have hn := neg_toNat_getD_topologicalKrullDim_eq (X := X) hd
  have hz : ∀ j : ℤ, j ≠ -(d : ℤ) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj (ωX).obj) := fun j hj =>
    isZero_homology_relativeDualizingComplex_of_ne_of_isProper f hCM hequi j (hn ▸ hj)
  haveI : (ωX).obj.IsGE (-(d : ℤ)) :=
    (DerivedCategory.isGE_iff _ _).2 fun j hj => hz j (by omega)
  haveI : (ωX).obj.IsLE (-(d : ℤ)) :=
    (DerivedCategory.isLE_iff _ _).2 fun j hj => hz j (by omega)
  have hex := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (ωX).obj (-(d : ℤ))
  let e : (ωX).obj ≅ (DerivedCategory.singleFunctor X.Modules (-(d : ℤ))).obj hex.choose :=
    hex.choose_spec.some
  let eH : ωM ≅ hex.choose :=
    eqToIso (congrArg (fun n => (DerivedCategory.homologyFunctor X.Modules n).obj (ωX).obj) hn) ≪≫
      (DerivedCategory.homologyFunctor X.Modules (-(d : ℤ))).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules (-(d : ℤ))).app _
  e ≪≫ (DerivedCategory.singleFunctor X.Modules (-(d : ℤ))).mapIso eH.symm ≪≫
    ((DerivedCategory.singleFunctors X.Modules).shiftIso (d : ℤ) (-(d : ℤ)) 0
      (by omega)).symm.app ωM

end DCAG.Duality

end
