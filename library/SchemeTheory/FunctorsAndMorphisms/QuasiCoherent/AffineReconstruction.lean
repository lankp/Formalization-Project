/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/AffineReconstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.QuasiCoherent.EquivalenceOfIso

/-!
# Modules over a ring and quasi-coherent modules on an affine scheme

## Main definitions

* `AlgebraicGeometry.affineQuasicoherentModulesEquiv`: for an affine scheme `X`, the category of
  modules over `Γ(X, ⊤)` is equivalent to that of quasi-coherent `𝒪_X`-modules.
* `AlgebraicGeometry.affineQuasicoherentModulesEquivCompι`: the functor of
  `affineQuasicoherentModulesEquiv` to all modules is isomorphic to the tilde functor followed by
  the pullback along `X.isoSpec.hom`.

## References

* [Stacks Project, Tag 0GP0](https://stacks.math.columbia.edu/tag/0GP0)
* [Stacks Project, Tag 0GPJ](https://stacks.math.columbia.edu/tag/0GPJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry

/-- For an affine scheme `X`, the category of modules over `Γ(X, ⊤)` is equivalent to that of
quasi-coherent `𝒪_X`-modules. -/
noncomputable def affineQuasicoherentModulesEquiv (X : Scheme.{u}) [IsAffine X] :
    ModuleCat.{u} Γ(X, ⊤) ≌ (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  tildeEquiv.trans (quasicoherentModulesEquivOfSchemeIso X.isoSpec).symm

/-- The functor of `affineQuasicoherentModulesEquiv` to all modules is the tilde functor followed by
the restriction along `X.isoSpec.hom`. -/
lemma affineQuasicoherentModulesEquiv_functor_comp_ι (X : Scheme.{u}) [IsAffine X] :
    (affineQuasicoherentModulesEquiv X).functor ⋙
        ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf) =
      tilde.functor Γ(X, ⊤) ⋙
        Scheme.Modules.restrictFunctor (f := X.isoSpec.hom) := rfl

/-- The functor of `affineQuasicoherentModulesEquiv` to all modules is isomorphic to the tilde
functor followed by the pullback along `X.isoSpec.hom`. -/
noncomputable def affineQuasicoherentModulesEquivCompι (X : Scheme.{u}) [IsAffine X] :
    (affineQuasicoherentModulesEquiv X).functor ⋙
        ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf) ≅
      tilde.functor Γ(X, ⊤) ⋙ Scheme.Modules.pullback X.isoSpec.hom :=
  eqToIso (affineQuasicoherentModulesEquiv_functor_comp_ι X) ≪≫
    Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback X.isoSpec.hom)

end AlgebraicGeometry
