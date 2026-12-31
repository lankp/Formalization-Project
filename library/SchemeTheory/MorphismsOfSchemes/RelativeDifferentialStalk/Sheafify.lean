/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/Sheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalk.Stalk
import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of the sheaf of relative differentials

For a morphism `O₁ ⟶ O₂` of sheaves of commutative rings on a topological space, the stalk at `x` of
the sheaf of relative differentials is the module of Kähler differentials of `O₂,ₓ` over `O₁,ₓ`.

## Main definitions

* `DCAG.RelativeDifferentialStalk.stalkModuleOfDifferentialsKaehlerLinearEquiv`: the isomorphism.
* `DCAG.RelativeDifferentialStalk.stalkSectionwiseLinearEquiv`: the stalks of the presheaf `U ↦
  Ω[O₂(U)⁄O₁(U)]` and of its sheafification agree.
* `DCAG.RelativeDifferentialStalk.stalkModuleOfDifferentialsLinearEquiv`: the stalks of the sheaf of
  relative differentials and of this sheafification agree.

## Main results

* `DCAG.RelativeDifferentialStalk.stalkModuleOfDifferentialsKaehlerLinearEquiv_germ_d`: the
  isomorphism is compatible with the universal derivations.

## References

* [Stacks Project, Tag 08TE](https://stacks.math.columbia.edu/tag/08TE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.SheafOfModules PresheafOfModules

universe u

namespace DCAG.RelativeDifferentialStalk

variable {X : TopCat.{u}} {O₁ O₂ : TopCat.Sheaf CommRingCat.{u} X} (φ : O₁ ⟶ O₂)

/-- The morphism from the presheaf of relative differentials to its sheafification is, on presheaves
of abelian groups, the morphism to the sheafification of presheaves of abelian groups. -/
public theorem toPresheaf_map_toSectionwiseDifferentialsSheaf :
    letI : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
      hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
    (PresheafOfModules.toPresheaf _).map (toSectionwiseDifferentialsSheaf.{u, u} φ) =
      CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          φ.hom).presheaf :=
  rfl

/-- The morphism from the presheaf of relative differentials to its sheafification is an isomorphism
on stalks. -/
public theorem isIso_stalkFunctor_map_toSectionwiseDifferentialsSheaf (x : X) :
    letI : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
      hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map (toSectionwiseDifferentialsSheaf.{u, u} φ))) := by
  let : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  rw [toPresheaf_map_toSectionwiseDifferentialsSheaf φ]
  exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ.hom).presheaf

/-- A morphism of presheaves of modules that is an isomorphism on the stalks at `x` gives a linear
equivalence of the stalks over the stalk of the presheaf of rings. -/
public noncomputable def stalkLinearEquivOfIsIso {R : X.Presheaf CommRingCat.{u}}
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (f : M ⟶ N) (x : X)
    (h : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map f))) :
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x)
      ≃ₗ[ToType (R.stalk x)]
      ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.presheaf x) :=
  letI := h
  LinearEquiv.ofBijective (presheafModuleStalkLinearMapCommRing M N f x)
    (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf _).map f)))

/-- The stalk of the sheafification of the presheaf of relative differentials as a module over the
stalk of `O₂`. -/
public noncomputable instance moduleStalkSectionwiseDifferentialsSheaf (x : X) :
    Module (ToType (O₂.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (sectionwiseDifferentialsSheaf.{u, u} φ).val.presheaf x)) :=
  inferInstanceAs (Module (ToType (O₂.presheaf.stalk x))
    (ToType (TopCat.Presheaf.stalk
      (show PresheafOfModules.{u} (O₂.presheaf ⋙ forget₂ CommRingCat RingCat) from
        (sectionwiseDifferentialsSheaf.{u, u} φ).val).presheaf x)))

/-- The stalk of the presheaf of relative differentials is the stalk of its sheafification. -/
public noncomputable def stalkSectionwiseLinearEquiv (x : X) :
    letI : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
      hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          φ.hom).presheaf x)
      ≃ₗ[ToType (O₂.presheaf.stalk x)]
      ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (sectionwiseDifferentialsSheaf.{u, u} φ).val.presheaf x) := by
  letI : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  exact stalkLinearEquivOfIsIso (R := O₂.presheaf) _ _ (toSectionwiseDifferentialsSheaf.{u, u} φ) x
    (isIso_stalkFunctor_map_toSectionwiseDifferentialsSheaf φ x)

/-- The isomorphism `moduleOfDifferentialsIsoSectionwise` induces isomorphisms of stalks. -/
public theorem isIso_stalkFunctor_map_moduleOfDifferentialsIsoSectionwise (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf (underlyingRingSheaf O₂).presheaf).map
        ((_root_.SheafOfModules.forget (underlyingRingSheaf O₂)).map
          (moduleOfDifferentialsIsoSectionwise.{u, u} φ).hom))) :=
  inferInstance

/-- The stalk of the sheaf of relative differentials is the stalk of the sheafification of the
presheaf of relative differentials. -/
public noncomputable def stalkModuleOfDifferentialsLinearEquiv (x : X) :
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (moduleOfDifferentials.{u, u, u} φ).val.presheaf x)
      ≃ₗ[ToType (O₂.presheaf.stalk x)]
      ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (sectionwiseDifferentialsSheaf.{u, u} φ).val.presheaf x) :=
  stalkLinearEquivOfIsIso (R := O₂.presheaf) _ _
    ((_root_.SheafOfModules.forget (underlyingRingSheaf O₂)).map
      (moduleOfDifferentialsIsoSectionwise.{u, u} φ).hom) x
    (isIso_stalkFunctor_map_moduleOfDifferentialsIsoSectionwise φ x)

/-- **Stacks 08TE.** The stalk at `x` of the sheaf of relative differentials of `O₁ ⟶ O₂` is the
module of Kähler differentials of `O₂,ₓ` over `O₁,ₓ`. -/
@[stacks 08TE "the identification"]
public noncomputable def stalkModuleOfDifferentialsKaehlerLinearEquiv (x : X)
    [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))] :
    letI := algebraStalk φ.hom x
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (moduleOfDifferentials.{u, u, u} φ).val.presheaf x)
      ≃ₗ[ToType (O₂.presheaf.stalk x)]
      KaehlerDifferential (ToType (O₁.presheaf.stalk x)) (ToType (O₂.presheaf.stalk x)) := by
  letI := algebraStalk φ.hom x
  exact
    ((stalkModuleOfDifferentialsLinearEquiv φ x).trans
      (stalkSectionwiseLinearEquiv φ x).symm).trans (stalkLinearEquiv φ.hom x)

/-- The equivalence `stalkLinearEquivOfIsIso` sends the germ of a section to the germ of its image.
-/
public theorem stalkLinearEquivOfIsIso_germ {R : X.Presheaf CommRingCat.{u}}
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) (f : M ⟶ N) (x : X)
    (h : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf _).map f)))
    (U : Opens X) (hx : x ∈ U) (m : M.obj (op U)) :
    stalkLinearEquivOfIsIso M N f x h
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.presheaf U x hx m) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) N.presheaf U x hx ((f.app (op U)).hom m) :=
  presheafModuleStalkLinearMapCommRing_germ M N f x U hx m

/-- The equivalence `stalkSectionwiseLinearEquiv` sends the germ of a section to the germ of its
image in the sheafification. -/
public theorem stalkSectionwiseLinearEquiv_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (m : (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
      φ.hom).obj (op U)) :
    stalkSectionwiseLinearEquiv φ x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            φ.hom).presheaf U x hx m) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (sectionwiseDifferentialsSheaf.{u, u} φ).val.presheaf U x hx
        (((toSectionwiseDifferentialsSheaf.{u, u} φ).app (op U)).hom m) :=
  stalkLinearEquivOfIsIso_germ (R := O₂.presheaf) _ _ _ x
    (isIso_stalkFunctor_map_toSectionwiseDifferentialsSheaf φ x) U hx m

/-- The equivalence `stalkModuleOfDifferentialsLinearEquiv` sends the germ of a section to the germ
of its image under the isomorphism of sheaves. -/
public theorem stalkModuleOfDifferentialsLinearEquiv_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (m : (moduleOfDifferentials.{u, u, u} φ).val.obj (op U)) :
    stalkModuleOfDifferentialsLinearEquiv φ x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (moduleOfDifferentials.{u, u, u} φ).val.presheaf U x hx m) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (sectionwiseDifferentialsSheaf.{u, u} φ).val.presheaf U x hx
        (((moduleOfDifferentialsIsoSectionwise.{u, u} φ).hom.val.app (op U)).hom m) :=
  stalkLinearEquivOfIsIso_germ (R := O₂.presheaf) _ _ _ x
    (isIso_stalkFunctor_map_moduleOfDifferentialsIsoSectionwise φ x) U hx m

/-- The value of `stalkModuleOfDifferentialsKaehlerLinearEquiv` in terms of the three equivalences
of which it is composed. -/
public theorem stalkModuleOfDifferentialsKaehlerLinearEquiv_apply (x : X)
    [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]
    (m : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (moduleOfDifferentials.{u, u, u} φ).val.presheaf x)) :
    letI := algebraStalk φ.hom x
    stalkModuleOfDifferentialsKaehlerLinearEquiv φ x m =
      stalkLinearEquiv φ.hom x
        ((stalkSectionwiseLinearEquiv φ x).symm
          (stalkModuleOfDifferentialsLinearEquiv φ x m)) :=
  rfl

/-- **Stacks 08TE.** The equivalence `stalkModuleOfDifferentialsKaehlerLinearEquiv` sends the germ
of the universal differential of a section to the universal differential of its germ. -/
@[stacks 08TE "compatibility with the universal derivations"]
public theorem stalkModuleOfDifferentialsKaehlerLinearEquiv_germ_d (x : X)
    [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]
    (i : OrderDual (TopologicalSpace.OpenNhds x)) (a : nhdRing O₂.presheaf i) :
    letI := algebraStalk φ.hom x
    stalkModuleOfDifferentialsKaehlerLinearEquiv φ x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (moduleOfDifferentials.{u, u, u} φ).val.presheaf (nhdOpen i) x (mem_nhdOpen i)
          ((universalDerivation.{u, u, u} φ).d a)) =
      KaehlerDifferential.D (ToType (O₁.presheaf.stalk x)) (ToType (O₂.presheaf.stalk x))
        (O₂.presheaf.germ (nhdOpen i) x (mem_nhdOpen i) a) := by
  let := algebraStalk φ.hom x
  have hfwd : stalkSectionwiseLinearEquiv φ x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            φ.hom).presheaf (nhdOpen i) x
          (mem_nhdOpen i)
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' φ.hom).d a)) =
      stalkModuleOfDifferentialsLinearEquiv φ x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (moduleOfDifferentials.{u, u, u} φ).val.presheaf (nhdOpen i) x (mem_nhdOpen i)
          ((universalDerivation.{u, u, u} φ).d a)) := by
    rw [stalkSectionwiseLinearEquiv_germ, stalkModuleOfDifferentialsLinearEquiv_germ]
    exact congrArg
      (fun z => TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (sectionwiseDifferentialsSheaf.{u, u} φ).val.presheaf (nhdOpen i) x (mem_nhdOpen i) z)
      (moduleOfDifferentialsIsoSectionwise_hom_app_d.{u, u} φ (op (nhdOpen i)) a).symm
  rw [stalkModuleOfDifferentialsKaehlerLinearEquiv_apply, ← hfwd, LinearEquiv.symm_apply_apply]
  exact stalkLinearEquiv_germ_D φ.hom x i a

end DCAG.RelativeDifferentialStalk

end
