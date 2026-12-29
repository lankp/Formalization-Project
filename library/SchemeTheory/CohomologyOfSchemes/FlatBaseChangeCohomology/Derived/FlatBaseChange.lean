/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Derived.Induction
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.LimitsOfSchemes.CanonicalAffine

/-!
# Flat base change ([Stacks, Tag 02KH])

Consider a cartesian square of schemes
```
X' --g'--> X
|f'        |f
S' --g-->  S
```
with `g` flat and `f` quasi-compact and quasi-separated, and let `ℱ` be a quasi-coherent
`𝒪_X`-module with pullback `ℱ' = (g')^* ℱ`. Then:

1. the base change map of [Stacks, Tag 02N7] is an isomorphism
   `g^* R^i f_* ℱ ⟶ R^i f'_* ℱ'` for every `i`;
2. if `S` and `S'` are affine, then `H^i(X, ℱ) ⊗_{Γ(S, 𝒪_S)} Γ(S', 𝒪_{S'}) = H^i(X', ℱ')`.

## Main definitions

* `DCAG.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeMap`: the base change map
  `g^* R^i f_* ℱ ⟶ R^i f'_* ℱ'` in degree `i`, the degree-`i` cohomology of the base change map
  of [Stacks, Tag 02N7] read through the exactness of `g^*`.

## Main results

* `DCAG.AlgebraicGeometry.FlatBaseChangeDerived.isIso_baseChangeMap_of_flat`: the base change map
  `g^* Rf_* ℱ ⟶ Rf'_* ℱ'` of [Stacks, Tag 02N7] is an isomorphism in `D⁺(𝒪_{S'})`.
* `DCAG.AlgebraicGeometry.FlatBaseChangeDerived.isIso_higherBaseChangeMap`: part (1).

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 02N7](https://stacks.math.columbia.edu/tag/02N7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
  RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChangeDerived

attribute [local instance] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- In a cartesian square with flat `g`, the base change `g'` of `g` is flat. -/
private theorem flat_snd_of_isPullback (H : IsPullback g' f' f g) [Flat g] : Flat g' :=
  MorphismProperty.of_isPullback H.flip inferInstance

/-- Pullback along a flat morphism of schemes is exact. -/
theorem preservesFiniteColimits_modulePullback' {A B : Scheme.{u}} (h : A ⟶ B) :
    PreservesFiniteColimits (modulePullback h.toLRSHom.toShHom) :=
  preservesFiniteColimits_modulePullback _

/-- **The base change map in degree `i`.** For a cartesian square of schemes with `g` flat and a
module `ℱ` on `X`, the morphism `g^* R^i f_* ℱ ⟶ R^i f'_* (g')^* ℱ`: the degree-`i` cohomology of
the base change map of [Stacks, Tag 02N7] at `ℱ`, read through the identification of
`H^i(g^* K)` with `g^* H^i(K)` that exactness of `g^*` provides, and of `(g')^*` of `ℱ` placed
in degree zero with `(g')^* ℱ` placed in degree zero. -/
def higherBaseChangeMap (H : IsPullback g' f' f g) [Flat g]
    (F : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (i : ℤ) :
    (modulePullback g.toLRSHom.toShHom).obj
        (((modulePushforward f.toLRSHom.toShHom).rightDerivedPlus i).obj F) ⟶
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedPlus i).obj
        ((modulePullback g'.toLRSHom.toShHom).obj F) :=
  have : Flat g' := MorphismProperty.of_isPullback H.flip inferInstance
  have := preservesFiniteLimits_pullback g
  have := preservesFiniteColimits_modulePullback' g
  (DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso
      (modulePullback g.toLRSHom.toShHom) i).inv.app
      ((modulePushforward f.toLRSHom.toShHom).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
    (DerivedCategory.Plus.homologyFunctor _ i).map
      ((schemeBaseChange f f' g g' H.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
    (DerivedCategory.Plus.homologyFunctor _ i).map
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedFunctorPlus.map
        (pullbackSingleIso g' F).hom)

/-- **[Stacks, Tag 02KH], part (1).** For a cartesian square of schemes with `g` flat and `f`
quasi-compact and quasi-separated, and a quasi-coherent `𝒪_X`-module `ℱ`, the base change map
`g^* R^i f_* ℱ ⟶ R^i f'_* (g')^* ℱ` is an isomorphism for every `i`. -/
@[stacks 02KH "part (1), in each degree i"]
theorem isIso_higherBaseChangeMap (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (i : ℤ) :
    IsIso (higherBaseChangeMap H F i) := by
  have := flat_snd_of_isPullback H
  have := preservesFiniteLimits_pullback g
  have := preservesFiniteColimits_modulePullback' g
  have h₂ : IsIso ((DerivedCategory.Plus.homologyFunctor _ i).map
      ((schemeBaseChange f f' g g' H.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
    have := baseChangeIsIso f g f' g' H F
    inferInstance
  exact IsIso.comp_isIso'
    (((DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso
      (modulePullback g.toLRSHom.toShHom) i).app _).isIso_inv)
    (IsIso.comp_isIso' h₂ ((DerivedCategory.Plus.homologyFunctor _ i).mapIso
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedFunctorPlus.mapIso
        (pullbackSingleIso g' F))).isIso_hom)

/-- The base change isomorphism `g^* R^i f_* ℱ ≅ R^i f'_* (g')^* ℱ` of part (1). -/
def higherBaseChangeIso (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (i : ℤ) :
    (modulePullback g.toLRSHom.toShHom).obj
        (((modulePushforward f.toLRSHom.toShHom).rightDerivedPlus i).obj F) ≅
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedPlus i).obj
        ((modulePullback g'.toLRSHom.toShHom).obj F) :=
  have := isIso_higherBaseChangeMap H F i
  asIso (higherBaseChangeMap H F i)

end DCAG.AlgebraicGeometry.FlatBaseChangeDerived

end
