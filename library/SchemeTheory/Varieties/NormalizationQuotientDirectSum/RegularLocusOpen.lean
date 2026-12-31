/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationQuotientDirectSum/RegularLocusOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import Preliminaries.MoreOnAlgebra.SingularLocus
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# The regular locus of a scheme on an affine open subset

The points of the regular locus of a scheme `X` in an affine open subset `U` correspond to the
primes of `Γ(X, U)` with regular localization. So if `Γ(X, U)` is J-1, then the regular locus of `X`
is open in `U`. The results are in the namespace
`DCAG.AlgebraicGeometry.NormalizationQuotientDirectSum`.

## Main results

* `isRegularLocalRing_localization_primeIdealOf_iff`: a point of `U` is regular exactly when the
  localization of `Γ(X, U)` at its prime is regular.
* `isOpen_regularLocus_inter_affineOpen`: if `Γ(X, U)` is J-1, then the intersection of the regular
  locus with `U` is open.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.NormalizationQuotientDirectSum

/-! ### From the ring-theoretic regular locus to the scheme-theoretic one -/

/-- Let `U` be an affine open subset of a scheme `X` and `x ∈ U`. Then `x` lies in the regular locus
of `X` if and only if the localization of `Γ(X, U)` at the prime ideal of `x` is a regular local
ring. -/
theorem isRegularLocalRing_localization_primeIdealOf_iff (X : Scheme.{u})
    (U : X.affineOpens) (x : X) (hxU : x ∈ U.val) :
    IsRegularLocalRing (Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) ↔
      x ∈ regularLocus X := by
  let _ := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let _ := U.2.isLocalization_stalk ⟨x, hxU⟩
  have e := (IsLocalization.algEquiv (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    (Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal)
    (X.presheaf.stalk x)).toRingEquiv
  exact ⟨fun h ↦ @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e,
    fun h ↦ @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.symm⟩

/-- Let `U` be an affine open subset of a scheme `X`. If the ring `Γ(X, U)` is J-1, then the
intersection of the regular locus of `X` with `U` is open. -/
theorem isOpen_regularLocus_inter_affineOpen (X : Scheme.{u}) (U : X.affineOpens)
    (hJ : IsJ1 Γ(X, U.val)) : IsOpen (regularLocus X ∩ (U.val : Set X)) := by
  have hpre : (Subtype.val : U.val → X) ⁻¹' regularLocus X =
      (fun y : U.val ↦ U.2.primeIdealOf y) ⁻¹'
        {p : PrimeSpectrum Γ(X, U.val) |
          IsRegularLocalRing (Localization.AtPrime p.asIdeal)} := by
    ext y
    exact (isRegularLocalRing_localization_primeIdealOf_iff X U y.1 y.2).symm
  have hopen : IsOpen ((Subtype.val : U.val → X) ⁻¹' regularLocus X) := by
    rw [hpre]
    exact hJ.preimage U.2.isoSpec.hom.base.hom.continuous
  have hset : regularLocus X ∩ (U.val : Set X) =
      (Subtype.val : U.val → X) '' ((Subtype.val : U.val → X) ⁻¹' regularLocus X) := by
    rw [Set.inter_comm]
    exact (Subtype.image_preimage_coe _ _).symm
  rw [hset]
  exact U.val.isOpen.isOpenMap_subtype_val _ hopen

end DCAG.AlgebraicGeometry.NormalizationQuotientDirectSum
