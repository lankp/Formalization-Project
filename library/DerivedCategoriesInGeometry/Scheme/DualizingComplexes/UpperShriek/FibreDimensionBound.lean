/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FibreDimensionBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.LocalCriterion
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.GlobalFromLocal
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.RingTheory.Depth.Rees
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizedExt
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MvPolynomialFiber
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap

/-!
# A lower bound for the cohomology of a relative dualizing complex

Let `R → A` be a finite type homomorphism of Noetherian rings, let `𝔮 ⊂ A` be a prime and let `d`
be the dimension at `𝔮` of the fibre of `Spec(A) → Spec(R)` through `𝔮`.  Then the localization at
`𝔮` of `H^i(ω^•_{A/R})` vanishes for every `i < -d`, where `ω^•_{A/R} = f^!(R)` is the relative
dualizing complex.

## Implementation notes

The relative dualizing complex of [Stacks, Tag 0E9M] is `f^!` applied to `R` placed in degree
zero, and `f^!` is only defined up to isomorphism; the statement below is therefore made for the
functor of an arbitrary polynomial presentation `R → P = R[x_1, …, x_n] → A`, which is stronger
than any statement about one chosen presentation.

The argument is the source's.  Writing `I = ker(P → A)` and `𝔯 ⊂ P` for the prime below `𝔮`, the
identification `f^!(R) = RHom_P(A, P)[n]` turns the claim into the vanishing of
`Ext^j_{P_𝔯}(A_𝔯, P_𝔯)` for `j < n - d`, which by Rees' theorem — [Stacks, Tag 0AVZ] — follows
from `depth_{I P_𝔯}(P_𝔯) ≥ n - d`.  That inequality is [Stacks, Tag 0BUY] applied to the flat
local homomorphism `R_𝔭 → P_𝔯` with Cohen--Macaulay closed fibre, which bounds the depth below by
the drop in dimension `dim((P ⊗_R κ(𝔭))_𝔯) - dim((A ⊗_R κ(𝔭))_𝔮)`; the codimension formula of
[Stacks, Tag 00P2] identifies that drop with `n - d`.

Cohomology is indexed so that the single complex of a module sits in degree zero, and the
localization of a cohomology module at `𝔮` is `LocalizedModule` at the prime complement; `𝔮` is
therefore in the support of `H^i(ω^•_{A/R})` exactly when the localization is nontrivial.

## References

* [Stacks Project, Tag 0E9P](https://stacks.math.columbia.edu/tag/0E9P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **Extension of scalars along `φ : R →+* P` carries `R` to `P`**, by the right unitor of the
tensor product. -/
public noncomputable def extendScalarsUnitIso {R P : Type u} [CommRing R] [CommRing P]
    (φ : R →+* P) :
    (ModuleCat.extendScalars.{u, u, u} φ).obj (ModuleCat.of R R) ≅ ModuleCat.of P P := by
  letI := φ.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R P P).toModuleIso

/-- **Derived base change along the polynomial algebra of a presentation carries the base ring to
that algebra**: the identification `R ⊗_R^L P = P` in degree zero. This is where the relative
dualizing complex `φ^!(R) = RHom_P(A, R ⊗_R^L P)[n]` becomes `RHom_P(A, P)[n]`. -/
public noncomputable def PolynomialPresentation.derivedExtensionUnitIso
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (p : PolynomialPresentation f) :
    (p.derivedExtension.{u, 0}).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
        (ModuleCat.of p.Poly p.Poly) := by
  let F := ModuleCat.extendScalars.{u, u, u} (MvPolynomial.C : R →+* p.Poly)
  letI : Limits.PreservesFiniteLimits F :=
    extendScalars_preservesFiniteLimits_of_flat'.{u, 0} _ p.flat_C
  change F.mapDerivedCategory.obj _ ≅ _
  exact (F.mapDerivedCategorySingleFunctor 0).app (ModuleCat.of R R) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).mapIso
      (extendScalarsUnitIso (MvPolynomial.C : R →+* p.Poly))

/-- A finite module over a Noetherian ring, placed in degree zero, is pseudo-coherent. -/
@[sga "6 I 5.0" "partial"]
public theorem isPseudoCoherent_single_of_finite
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  let K := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M
  change DCAG.PseudoCoherence.IsPseudoCoherent K
  refine (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    K 0 (M : Type u)).2.1.mpr ⟨⟨0, ?_⟩, ?_⟩
  · exact fun i hi => DerivedCategory.isZero_of_isLE K 0 i hi
  · intro i
    by_cases hi : i = 0
    · subst i
      have hM : Module.Finite R ((𝟭 (ModuleCat.{u} R)).obj M) := by
        simpa using (inferInstance : Module.Finite R M)
      exact Module.Finite.equiv
        (((DerivedCategory.singleFunctorCompHomologyFunctorIso
          (ModuleCat.{u} R) 0).app M).symm.toLinearEquiv)
    · have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
        rcases lt_or_gt_of_ne hi with h | h
        · exact DerivedCategory.isZero_of_isGE K 0 i h
        · exact DerivedCategory.isZero_of_isLE K 0 i h
      let : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) :=
        ModuleCat.isZero_iff_subsingleton.mp hz
      exact Module.Finite.of_finite

/-- The target of a polynomial presentation, restricted along the presenting surjection, is a
finite module over the polynomial algebra. -/
public theorem finite_restrictScalars_ulift
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (p : PolynomialPresentation f) :
    Module.Finite p.Poly
      ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))) := by
  let g : p.Poly →ₗ[p.Poly] ↑((ModuleCat.restrictScalars p.toRingHom).obj
      (ModuleCat.of A (ULift.{u} A))) :=
    { toFun := fun x => ULift.up (p.toRingHom x),
      map_add' := fun x y => congrArg ULift.up (map_add p.toRingHom x y),
      map_smul' := by
        intro x y
        change ULift.up (p.toRingHom (x * y)) = ULift.up (p.toRingHom x * p.toRingHom y)
        simp }
  refine Module.Finite.of_surjective g ?_
  intro x
  obtain ⟨a⟩ := x
  obtain ⟨b, hb⟩ := p.surjective a
  exact ⟨b, congrArg ULift.up hb⟩

end Dualizing

end
