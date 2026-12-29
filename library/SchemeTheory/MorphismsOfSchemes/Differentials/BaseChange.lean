/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Differentials.Stalk
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Perfect.BaseChangeStalkCartesian
public import SchemeTheory.Schemes.PullbackSections.Affine
public import Preliminaries.CommutativeAlgebra.Kaehler.PushoutBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative differentials under base change and of a fibre product

For a cartesian square of schemes

```
X <--g'-- X'
|         |
f         f'
v         v
S <--g--- S'
```

the canonical map `g'^* Ω_{X/S} ⟶ Ω_{X'/S'}` of Stacks Project, Tag 01UV is an isomorphism: the
sheaf of relative differentials is compatible with base change. For two morphisms `f : X ⟶ S` and
`g : Y ⟶ S` with the same target and the two projections `p`, `q` of a fibre product `W` of `f`
and `g`, the two canonical maps exhibit `Ω_{W/S}` as the direct sum of `p^* Ω_{X/S}` and
`q^* Ω_{Y/S}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback`: **Stacks Project,
  Tag 01V0.**

## Implementation notes

Base change is proved on local rings, through
`AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_stalk`. At a point `x'` of `X'`
the local ring `𝒪_{X',x'}` is a localization of `𝒪_{X,g' x'} ⊗_{𝒪_{S,f(g' x')}} 𝒪_{S',f' x'}`, by
`AlgebraicGeometry.BaseChangeStalk.cartesian_stalk_isLocalization`, hence formally étale over
that tensor product; so the required equivalence of Kähler differentials is
`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtalePushout`. No affine-local reduction is
needed: the two inputs are both statements about an arbitrary cartesian square.

The fibre product statement is then deduced from base change rather than the other way round,
which inverts the dependency of the source — there Tag 01V1 is proved from Tag 01V0 and Tag 01UX.
Base change at a point is available directly from commutative algebra, whereas the splitting of
the direct sum is not, so this order needs no third input. Concretely: `p^* Ω_{X/S} ⟶ Ω_{W/S}` is
a monomorphism because its composite with `Ω_{W/S} ⟶ Ω_{W/Y}` is the base change isomorphism for
the square `(p, q, f, g)`, and `q^* Ω_{Y/S} ⟶ Ω_{W/S} ⟶ Ω_{W/X}` is the base change isomorphism
for the flipped square, which splits the exact sequence
`p^* Ω_{X/S} ⟶ Ω_{W/S} ⟶ Ω_{W/X} ⟶ 0` of Tag 01UX. Both composites are identified with canonical
maps by `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_comp`, so no compatibility of
choices is checked by hand.

The structure morphism `W ⟶ S` is written as `p ≫ f`; the pullback condition identifies it with
`q ≫ g`, and `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_comp` takes the intermediate
structure morphism as a parameter precisely so that this identification never has to be
transported along.

## References

* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
* [Stacks Project, Tag 01V1](https://stacks.math.columbia.edu/tag/01V1)
* [Stacks Project, Tag 00RV](https://stacks.math.columbia.edu/tag/00RV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Stacks Project, Tag 01V0.** For a cartesian square of schemes with left edge `f' : X' ⟶ S'`,
right edge `f : X ⟶ S` and top edge `g' : X' ⟶ X`, the canonical map
`g'^* Ω_{X/S} ⟶ Ω_{X'/S'}` of Tag 01UV is an isomorphism. -/
@[stacks 01V0]
theorem isIso_relativeDifferentialsMap_of_isPullback {X' X S' S : Scheme.{u}} (g' : X' ⟶ X)
    (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (h : IsPullback g' f' f g) :
    IsIso (relativeDifferentialsMap g' f f' g h.w) := by
  refine isIso_relativeDifferentialsMap_of_stalk g' f f' g h.w fun x => ?_
  intro R A B C
  let : Algebra R A := (f.stalkMap (g'.base x)).hom.toAlgebra
  let : Algebra A C := (g'.stalkMap x).hom.toAlgebra
  let : Algebra B C := (f'.stalkMap x).hom.toAlgebra
  let : Algebra R B :=
    (eqToHom (congrArg (fun z => S.presheaf.stalk z)
        (congrArg (fun k : X' ⟶ S => k.base x) h.w)) ≫ g.stalkMap (f'.base x)).hom.toAlgebra
  obtain ⟨φ, hleft, hright, M, hloc⟩ :=
    BaseChangeStalk.cartesian_stalk_isLocalization g' f' f g h x
  let T : Type u := TensorProduct R A B
  let : Algebra B T := Algebra.TensorProduct.rightAlgebra
  let : Algebra T C := φ.toAlgebra
  let : IsScalarTower A T C :=
    IsScalarTower.of_algebraMap_eq fun a => (DFunLike.congr_fun hleft a).symm
  let : IsScalarTower B T C :=
    IsScalarTower.of_algebraMap_eq fun b => (DFunLike.congr_fun hright b).symm
  let : Algebra.IsPushout R B A T :=
    (inferInstance : Algebra.IsPushout R A B (TensorProduct R A B)).symm
  let M' : Submonoid T := M
  let : IsLocalization M' C := hloc
  let : Algebra.FormallyEtale T C := Algebra.FormallyEtale.of_isLocalization M'
  exact ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtalePushout R A B T C,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtalePushout_tmul_D R A B T C⟩

end AlgebraicGeometry.Scheme.Hom

end
