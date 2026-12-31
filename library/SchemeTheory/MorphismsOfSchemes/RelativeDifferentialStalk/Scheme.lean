/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalk.Sheafify
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative

/-!
# Stalks of the relative differentials of a morphism of schemes

For a morphism `f : X ⟶ S` of schemes, the stalk at `x` of the sheaf of relative differentials is
the module of Kähler differentials of `𝒪_{X,x}` over the stalk of `f⁻¹ 𝒪_S`.

## Main definitions

* `DCAG.RelativeDifferentialStalk.relativeDifferentialsStalkLinearEquiv`: the isomorphism.

## Main results

* `DCAG.RelativeDifferentialStalk.relativeDifferentialsStalkLinearEquiv_germ_d`: it is compatible
  with the universal derivations.

## References

* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
* [Stacks Project, Tag 08TE](https://stacks.math.columbia.edu/tag/08TE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.SheafOfModules PresheafOfModules

universe u

namespace DCAG.RelativeDifferentialStalk

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
  [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]

/-- The stalk of the sheaf of relative differentials as a module over the local ring. -/
public noncomputable instance moduleStalkRelativeDifferentials :
    Module (ToType (X.sheaf.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (Scheme.Hom.relativeDifferentials f).val.presheaf x)) :=
  inferInstanceAs (Module (ToType (X.sheaf.presheaf.stalk x))
    (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (moduleOfDifferentials.{u, u, u} (inverseImageStructureMap f)).val.presheaf x)))

/-- The stalk of the sheaf of relative differentials of a morphism of schemes is the module of
Kähler differentials of `𝒪_{X,x}` over the stalk of `f⁻¹ 𝒪_S`. -/
public noncomputable def relativeDifferentialsStalkLinearEquiv :
    letI := algebraStalk (inverseImageStructureMap f).hom x
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (Scheme.Hom.relativeDifferentials f).val.presheaf x)
      ≃ₗ[ToType (X.sheaf.presheaf.stalk x)]
      KaehlerDifferential
        (ToType (((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf.stalk x))
        (ToType (X.sheaf.presheaf.stalk x)) := by
  letI := algebraStalk (inverseImageStructureMap f).hom x
  exact stalkModuleOfDifferentialsKaehlerLinearEquiv (inverseImageStructureMap f) x

/-- The isomorphism `relativeDifferentialsStalkLinearEquiv` sends the germ of the universal
differential of a section to the universal differential of its germ. -/
public theorem relativeDifferentialsStalkLinearEquiv_germ_d
    (i : OrderDual (TopologicalSpace.OpenNhds x)) (a : nhdRing X.sheaf.presheaf i) :
    letI := algebraStalk (inverseImageStructureMap f).hom x
    relativeDifferentialsStalkLinearEquiv f x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (Scheme.Hom.relativeDifferentials f).val.presheaf (nhdOpen i) x (mem_nhdOpen i)
          ((Scheme.Hom.universalRelativeDerivation f).d a)) =
      KaehlerDifferential.D
        (ToType (((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf.stalk x))
        (ToType (X.sheaf.presheaf.stalk x))
        (X.sheaf.presheaf.germ (nhdOpen i) x (mem_nhdOpen i) a) :=
  stalkModuleOfDifferentialsKaehlerLinearEquiv_germ_d (inverseImageStructureMap f) x i a

end DCAG.RelativeDifferentialStalk

end
