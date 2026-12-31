/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Preliminaries.CommutativeAlgebra.Kaehler.PushoutBaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Differentials.Stalk
public import SchemeTheory.MorphismsOfSchemes.Pullback.StalkCartesian
public import SchemeTheory.Schemes.PullbackSections.Affine
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative differentials under base change

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback`: for a cartesian
  square of schemes the map `g'^* Ω_{X/S} ⟶ Ω_{X'/S'}` is an isomorphism.

## References

* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- For a cartesian square of schemes with `f' : X' ⟶ S'` over `f : X ⟶ S`, the map `g'^* Ω_{X/S} ⟶
Ω_{X'/S'}` is an isomorphism ([Stacks, Tag 01V0]). -/
@[stacks 01V0]
theorem isIso_relativeDifferentialsMap_of_isPullback {X' X S' S : Scheme.{u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (h : IsPullback g' f' f g) :
    IsIso (relativeDifferentialsMap g' f f' g h.w) := by
  refine isIso_relativeDifferentialsMap_of_stalk g' f f' g h.w fun x ↦ ?_
  intro R A B C
  let : Algebra R A := (f.stalkMap (g'.base x)).hom.toAlgebra
  let : Algebra A C := (g'.stalkMap x).hom.toAlgebra
  let : Algebra B C := (f'.stalkMap x).hom.toAlgebra
  let : Algebra R B :=
    (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z)
        (congrArg (fun k : X' ⟶ S ↦ k.base x) h.w)) ≫ g.stalkMap (f'.base x)).hom.toAlgebra
  obtain ⟨φ, hleft, hright, M, hloc⟩ :=
    BaseChangeStalk.cartesian_stalk_isLocalization g' f' f g h x
  let T : Type u := TensorProduct R A B
  let : Algebra B T := Algebra.TensorProduct.rightAlgebra
  let : Algebra T C := φ.toAlgebra
  let : IsScalarTower A T C :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (DFunLike.congr_fun hleft a).symm
  let : IsScalarTower B T C :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (DFunLike.congr_fun hright b).symm
  let : Algebra.IsPushout R B A T :=
    (inferInstance : Algebra.IsPushout R A B (TensorProduct R A B)).symm
  let M' : Submonoid T := M
  let : IsLocalization M' C := hloc
  let : Algebra.FormallyEtale T C := Algebra.FormallyEtale.of_isLocalization M'
  exact ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtalePushout R A B T C,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtalePushout_tmul_D R A B T C⟩

end AlgebraicGeometry.Scheme.Hom
