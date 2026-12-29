/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorHomTransposeScalarLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTensorHomTranspose
public import Preliminaries.MoreOnAlgebra.TensorCovariantKFlatLift

/-!
# The keystone's change-of-rings map as a [stacks 0A63] transpose

At the scalar lift `f' : ULift R →+* ULift A` of a ring map and the scalar lift `K₀` of a K-flat
complex `L`, the localization of the chain-level map
`DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap f' K₀ J I q` is a composite of
[stacks 0A63] transposes and the K-flat and K-injective comparisons. This is
`Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTensorHomTranspose`, stated for rings of
one
universe, at the rings `ULift R` and `ULift A` of the universe `max uR uA uM`, with the
K-flatness of the Hom-source given by `DCAG.DerivedHom.BaseChange.kFlat_scalarLift`.

Substituted into `DCAG.DerivedHom.BaseChange.derivedHomChangeOfRingsModelIso_hom_scalarLift`, it
removes the last factor of the `ν` side of the keystone that is not a unit, a counit, a
localization comparison or a K-flat description. The keystone equation `ν ≫ μ' = 𝟙` of
`Dualizing.tensorBaseChangeMor_eq_iff_section_comp` is not proved here.

## Main results

* `DCAG.DerivedHom.BaseChange.Q_map_homComplexChangeOfRingsMap_scalarLift`: the localized
  change-of-rings map at the keystone's data, as a [stacks 0A63] transpose.

## Implementation notes

The complex `J` is left arbitrary. In the keystone it is a K-injective resolution of the scalar
lift of `A ⊗_R (K ⊗_R L)`, supplied by
`DCAG.DerivedHom.BaseChange.exists_tensorKFlatKInjectiveLift`.

No `@[stacks]` attribute is placed here: this file only rewrites one factor of an open
obligation, and covers no tag.

## References

* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.ExtendScalars

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

universe uR uA uM

namespace DCAG.DerivedHom.BaseChange

/-- **The keystone's change-of-rings map as a [stacks 0A63] transpose.** At the scalar lift `f'`
of `f` and the scalar lift `K₀` of a K-flat complex `L`, for any complex `J`, any K-injective `I`
and any `q`, the localization of `homComplexChangeOfRingsMap f' K₀ J I q` is the inverse
[stacks 0A63] transpose of the K-flat comparison followed by `Q W`, followed by the K-injective
Hom comparison. This is `DCAG.DerivedHom.BaseChangeIso.Q_map_homComplexChangeOfRingsMap_eq` at
these data. -/
theorem Q_map_homComplexChangeOfRingsMap_scalarLift
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hL : IsKFlat.{uR, max uR uA uM} L) :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L
    ∀ (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
      (I : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ℤ)
      [I.IsKInjective]
      (q : (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
        f').obj J ⟶ I),
    let adj := (ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').mapHomologicalComplex
      (ComplexShape.up ℤ)
    let Z := CochainComplex.HomComplexR (ULift.{max uR uA uM} A)
      ((CochainComplex.extendScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM} f').obj K₀) J
    let P := (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
      f').obj Z
    let W := adj.homEquiv (P ⊗ K₀) J
        ((extendScalarsMonoidalIso f' P K₀).inv ≫
          DerivedInternalHom.Model.uncurry (adj.counit.app Z)) ≫ q
    DerivedCategory.Q.map
          (DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap f' K₀ J I q) =
      (DerivedInternalHom.Model.homEquiv (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj K₀)
            (DerivedCategory.Q.obj I)).symm
          (((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).tensorIso P K₀
              (kFlat_scalarLift.{uR, max uR uA uM} R L hL)).hom ≫
            DerivedCategory.Q.map W) ≫
        ((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).homIso K₀ I).hom := by
  intro f' K₀ J I hI q adj Z P W
  exact DCAG.DerivedHom.BaseChangeIso.Q_map_homComplexChangeOfRingsMap_eq
    f' K₀ J I q (kFlat_scalarLift.{uR, max uR uA uM} R L hL)

end DCAG.DerivedHom.BaseChange

end
