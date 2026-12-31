/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/TildePullbackBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Pullback of associated sheaves and base change

For a ring homomorphism `R → S` and a map `g : M ⟶ N` of `R`-modules, if the pullback of `g^~` to
`Spec S` is an isomorphism, then `S ⊗_R g` is bijective.

## Main results

* `AlgebraicGeometry.bijective_baseChange_of_isIso_pullback_map_tilde`,
  `AlgebraicGeometry.bijective_rTensor_of_isIso_pullback_map_tilde`: this statement, for
  `LinearMap.baseChange` and for `LinearMap.rTensor`.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If the pullback of `g^~` along `Spec S ⟶ Spec R` is an isomorphism, then `S ⊗_R g` is bijective.
-/
theorem bijective_baseChange_of_isIso_pullback_map_tilde (R S : Type u) [CommRing R]
    [CommRing S] (f : R →+* S) (M N : ModuleCat.{u} R) (g : M ⟶ N)
    (h : IsIso ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).map
      ((tilde.functor (CommRingCat.of R)).map g))) :
    letI : Algebra R S := f.toAlgebra
    Function.Bijective (g.hom.baseChange S) := by
  let _ : Algebra R S := f.toAlgebra
  set η := pullbackTildeIso (CommRingCat.of R) (CommRingCat.of S) (CommRingCat.ofHom f)
  have hcomp : IsIso (η.hom.app M ≫ (tilde.functor (CommRingCat.of S)).map
      ((ModuleCat.extendScalars (CommRingCat.ofHom f).hom).map g)) := by
    rw [← Functor.comp_map, ← η.hom.naturality g]
    exact IsIso.comp_isIso' h (η.app N).isIso_hom
  have htilde : IsIso ((tilde.functor (CommRingCat.of S)).map
      ((ModuleCat.extendScalars (CommRingCat.ofHom f).hom).map g)) :=
    IsIso.of_isIso_comp_left (η.hom.app M) _
  have hext := (tilde.fullyFaithfulFunctor (R := CommRingCat.of S)).isIso_of_isIso_map
    ((ModuleCat.extendScalars (CommRingCat.ofHom f).hom).map g)
  rwa [ConcreteCategory.isIso_iff_bijective] at hext

/-- If the pullback of `g^~` along `Spec S ⟶ Spec R` is an isomorphism, then `g ⊗_R S` is bijective.
-/
theorem bijective_rTensor_of_isIso_pullback_map_tilde (R S : Type u) [CommRing R]
    [CommRing S] (f : R →+* S) (M N : ModuleCat.{u} R) (g : M ⟶ N)
    (h : IsIso ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).map
      ((tilde.functor (CommRingCat.of R)).map g))) :
    letI : Algebra R S := f.toAlgebra
    Function.Bijective (g.hom.rTensor S) := by
  let _ : Algebra R S := f.toAlgebra
  have hb := bijective_baseChange_of_isIso_pullback_map_tilde R S f M N g h
  rw [LinearMap.baseChange_eq_lTensor] at hb
  exact (LinearMap.lTensor_bij_iff_rTensor_bij S g.hom).1 hb

end AlgebraicGeometry
