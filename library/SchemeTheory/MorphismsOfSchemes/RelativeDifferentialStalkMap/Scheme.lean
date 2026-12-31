/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalkMap/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalk.Scheme
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Kaehler
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap

/-!
# The stalks of the sheaf of relative differentials

For a morphism of schemes `f : X ⟶ S`, the stalk of `Ω_{X/S}` at `x` is `Ω[𝒪_{X,x}⁄𝒪_{S,f x}]`.

## Main definitions

* `DCAG.RelativeDifferentialStalkMap.relativeDifferentialsStalkKaehlerEquiv`: the isomorphism.

## Main results

* `DCAG.RelativeDifferentialStalkMap.relativeDifferentialsStalkKaehlerEquiv_germ_d`: it takes the
  germ of `d a` to `d` of the germ of `a`.

## References

* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
* [Stacks Project, Tag 01V9](https://stacks.math.columbia.edu/tag/01V9)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.SheafOfModules
open DCAG.RelativeDifferentialStalk

universe u

namespace DCAG.RelativeDifferentialStalkMap

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-- The stalk of `f⁻¹ 𝒪_S` at `x`. -/
noncomputable abbrev inverseImageStalk : Type u :=
  ToType (((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf.stalk x)

/-- The ring `𝒪_{X,x}` as an algebra over `𝒪_{S,f x}`. -/
noncomputable abbrev algebraStalkMap :
    Algebra (ToType (S.presheaf.stalk (f x))) (ToType (X.sheaf.presheaf.stalk x)) :=
  (f.stalkMap x).hom.toAlgebra

/-- The stalk of `f⁻¹ 𝒪_S` at `x` as an algebra over `𝒪_{S,f x}`. -/
noncomputable abbrev algebraStalkInverseImage :
    Algebra (ToType (S.presheaf.stalk (f x))) (inverseImageStalk f x) :=
  (SheafifyStalk.stalkInverseImageStructureSheafIso f x).inv.hom.toAlgebra

/-- The composite `𝒪_{S,f x} ⟶ (f⁻¹ 𝒪_S)_x ⟶ 𝒪_{X,x}` is the map of local rings of `f`. -/
theorem isScalarTower_stalk :
    letI := algebraStalkMap f x
    letI := algebraStalkInverseImage f x
    letI := algebraStalk (inverseImageStructureMap f).hom x
    IsScalarTower (ToType (S.presheaf.stalk (f x))) (inverseImageStalk f x)
      (ToType (X.sheaf.presheaf.stalk x)) := by
  let := algebraStalkMap f x
  let := algebraStalkInverseImage f x
  let := algebraStalk (inverseImageStructureMap f).hom x
  refine IsScalarTower.of_algebraMap_eq' ?_
  simp only [RingHom.algebraMap_toAlgebra]
  exact SheafifyStalk.stalkMap_hom_eq_comp f x

/-- The map `𝒪_{S,f x} ⟶ (f⁻¹ 𝒪_S)_x` is surjective. -/
theorem surjective_algebraMap_stalkInverseImage :
    letI := algebraStalkInverseImage f x
    Function.Surjective
      (algebraMap (ToType (S.presheaf.stalk (f x))) (inverseImageStalk f x)) := by
  let := algebraStalkInverseImage f x
  intro b
  refine ⟨(SheafifyStalk.stalkInverseImageStructureSheafIso f x).hom.hom b, ?_⟩
  exact congrArg (fun z ↦ CommRingCat.Hom.hom z b)
    (SheafifyStalk.stalkInverseImageStructureSheafIso f x).hom_inv_id

/-- The isomorphism of the Kähler differentials of `𝒪_{X,x}` over `𝒪_{S,f x}` with those over `(f⁻¹
𝒪_S)_x`. -/
noncomputable def kaehlerStalkBaseEquiv :
    letI := algebraStalkMap f x
    letI := algebraStalkInverseImage f x
    letI := algebraStalk (inverseImageStructureMap f).hom x
    KaehlerDifferential (ToType (S.presheaf.stalk (f x))) (ToType (X.sheaf.presheaf.stalk x))
      ≃ₗ[ToType (X.sheaf.presheaf.stalk x)]
      KaehlerDifferential (inverseImageStalk f x) (ToType (X.sheaf.presheaf.stalk x)) := by
  letI := algebraStalkMap f x
  letI := algebraStalkInverseImage f x
  letI := algebraStalk (inverseImageStructureMap f).hom x
  letI := isScalarTower_stalk f x
  exact kaehlerMapEquivOfSurjective _ _ _ (surjective_algebraMap_stalkInverseImage f x)

variable [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]

/-- The isomorphism of the stalk of `Ω_{X/S}` at `x` with `Ω[𝒪_{X,x}⁄𝒪_{S,f x}]`. -/
noncomputable def relativeDifferentialsStalkKaehlerEquiv :
    letI := algebraStalkMap f x
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (Scheme.Hom.relativeDifferentials f).val.presheaf x)
      ≃ₗ[ToType (X.sheaf.presheaf.stalk x)]
      KaehlerDifferential (ToType (S.presheaf.stalk (f x)))
        (ToType (X.sheaf.presheaf.stalk x)) := by
  letI := algebraStalkMap f x
  letI := algebraStalkInverseImage f x
  letI := algebraStalk (inverseImageStructureMap f).hom x
  exact (relativeDifferentialsStalkLinearEquiv f x).trans (kaehlerStalkBaseEquiv f x).symm

/-- The isomorphism `relativeDifferentialsStalkKaehlerEquiv f x` is the stalk of the differentials
over `f⁻¹ 𝒪_S` followed by the inverse of `kaehlerStalkBaseEquiv f x`. -/
theorem relativeDifferentialsStalkKaehlerEquiv_apply
    (m : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (Scheme.Hom.relativeDifferentials f).val.presheaf x)) :
    letI := algebraStalkMap f x
    letI := algebraStalkInverseImage f x
    letI := algebraStalk (inverseImageStructureMap f).hom x
    relativeDifferentialsStalkKaehlerEquiv f x m =
      (kaehlerStalkBaseEquiv f x).symm (relativeDifferentialsStalkLinearEquiv f x m) :=
  rfl

/-- The isomorphism `relativeDifferentialsStalkKaehlerEquiv f x` takes the germ of `d a` to `d` of
the germ of `a`. -/
theorem relativeDifferentialsStalkKaehlerEquiv_germ_d
    (i : OrderDual (TopologicalSpace.OpenNhds x)) (a : nhdRing X.sheaf.presheaf i) :
    letI := algebraStalkMap f x
    relativeDifferentialsStalkKaehlerEquiv f x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (Scheme.Hom.relativeDifferentials f).val.presheaf (nhdOpen i) x (mem_nhdOpen i)
          ((Scheme.Hom.universalRelativeDerivation f).d a)) =
      KaehlerDifferential.D (ToType (S.presheaf.stalk (f x)))
        (ToType (X.sheaf.presheaf.stalk x))
        (X.sheaf.presheaf.germ (nhdOpen i) x (mem_nhdOpen i) a) := by
  let := algebraStalkMap f x
  let := algebraStalkInverseImage f x
  let := algebraStalk (inverseImageStructureMap f).hom x
  let := isScalarTower_stalk f x
  rw [relativeDifferentialsStalkKaehlerEquiv_apply,
    relativeDifferentialsStalkLinearEquiv_germ_d]
  exact kaehlerMapEquivOfSurjective_symm_D _ _ _
    (surjective_algebraMap_stalkInverseImage f x) _

end DCAG.RelativeDifferentialStalkMap
