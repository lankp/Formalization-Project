/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TautologicalRankTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Tautological data from an invertible quotient, and the base-change clause beyond rank one

A tautological datum on `𝐏(F)`, `DCAG.RelativeProj.TautologicalDatum`, is an invertible
module on `𝐏(F)` together with a surjection onto it from `π^*F`. It carries no graded
compatibility, so an *invertible quotient of `F` on the base* already produces one: if
`q : F ⟶ L` is an epimorphism onto an invertible `L`, then `π^*L` is invertible and `π^*q` is
an epimorphism onto it, because `π^*` is a left adjoint.

That is `DCAG.RelativeProj.TautologicalDatum.ofInvertibleQuotient`;
`DCAG.RelativeProj.TautologicalDatum.ofInvertible` is the case `L = F`, `q = 𝟙`. The module
need not be invertible and the universal surjection need not be an identity morphism: at
`F = M ⊞ M` and `q = biprod.fst` it is the pullback of a projection out of a biproduct.

## Main results

* `DCAG.RelativeProj.SheafOfModules.isQuasicoherent_biprod_of_isAffine`: a biproduct of
  quasi-coherent modules on an affine scheme is quasi-coherent.

## Implementation notes

The data constructed here are not universal: their twist `π^*L` is pulled back from the base,
whereas `𝒪_{𝐏(F)}(1)` is not. The categorical statement `isZero_of_isIso_biprod_fst` shows that
the quotient map `biprod.fst : M ⊞ M ⟶ M` is an isomorphism only if `M` is a zero object; the
rank of `M ⊞ M` is not computed.

Quasi-coherence of a biproduct is derived from the middle case of Stacks Tag 01IE,
`DCAG.AlgebraicGeometry.QuasicoherentExtension.isQuasicoherent_middle_of_shortExact`, which
carries `[IsAffine X]`. It is needed only for the module on the old base: the module on the new
base is a pullback, and pullbacks of quasi-coherent modules are quasi-coherent.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01IE](https://stacks.math.columbia.edu/tag/01IE)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

/-! ### Two ingredients: biproducts of quasi-coherent modules, and non-degeneracy -/

/-- A biproduct of quasi-coherent modules on an affine scheme is quasi-coherent. -/
instance SheafOfModules.isQuasicoherent_biprod_of_isAffine {X : Scheme.{u}} [IsAffine X]
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] : (M ⊞ N).IsQuasicoherent := by
  exact DCAG.AlgebraicGeometry.QuasicoherentExtension.isQuasicoherent_middle_of_shortExact _
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact

/-- The pullback of a module invertible in the sense of
`AlgebraicGeometry.SheafOfModules.IsInvertible` is invertible in the same sense. -/
theorem isInvertible_pullback_obj {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M) :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback g).obj M) :=
  (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    (@DCAG.Modules.isInvertible_pullback _ _ g M
      ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hM))

end DCAG.RelativeProj

end
