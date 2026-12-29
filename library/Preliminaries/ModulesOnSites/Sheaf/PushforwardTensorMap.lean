/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardTensorMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The canonical map `F ⊗ f_*G ⟶ f_*(f^*F ⊗ G)` for a morphism of ringed topoi

Let `(f, f♯) : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi, let `F` be a sheaf of
`O_D`-modules and let `G` be a sheaf of `O_C`-modules. There is a canonical morphism

`F ⊗_{O_D} f_*G ⟶ f_*(f^*F ⊗_{O_C} G)`

of sheaves of `O_D`-modules, namely the adjoint transpose of

`f^*(F ⊗_{O_D} f_*G) = f^*F ⊗_{O_C} f^*f_*G ⟶ f^*F ⊗_{O_C} G`,

where the equality is the comparison of Stacks 03EL and the second map is the identity of `f^*F`
tensored with the counit `f^*f_*G ⟶ G` of the adjunction of Stacks 03D7.

This file builds that morphism and records when it is invertible: it is the unit of the
adjunction at `F ⊗_{O_D} f_*G` followed by the direct image of an isomorphism, so it is an
isomorphism as soon as the counit is invertible at `G` and the unit is invertible at
`F ⊗_{O_D} f_*G`. Both conditions hold for every `F` and `G` when `f` is a closed immersion of
topoi with locally surjective structure map, which is the situation of Stacks 04G0.

## Main definitions

* `DCAG.ProjectionFormula.adjunctionTensorMapSnd`: the abstract construction, for an adjunction
  `L ⊣ R` between categories equipped with bifunctors `A` and `B` and an oplax comparison
  `α : A ⋙ L ⟶ L.prod L ⋙ B`; it is `CategoryTheory.adjunctionTensorMap` with the
  counit in the *second* tensor factor rather than the first.

## Main results

* `DCAG.ProjectionFormula.adjunctionTensorMapSnd_natural` and
  `DCAG.SheafOfModules.pushforwardTensorMap_natural`: naturality in both module arguments.

## Implementation notes

`CategoryTheory.adjunctionTensorMap`, already in this repository, is the same
construction with the two tensor factors interchanged: it produces
`R G ⊗ H ⟶ R (G ⊗ L H)`, which is the shape of the projection formula of Stacks 0FZE. The shape
needed here is `H ⊗ R G ⟶ R (L H ⊗ G)`, which is the shape in which Stacks 04G0 and the
closed-immersion lemmas state their canonical map. The two differ by the braiding of the tensor
product and are *not* the same morphism between the same objects, so the second one is
constructed rather than obtained from the first; its three identities are proved by the same
arguments, with the two factors exchanged.

Only the oplax direction of the Stacks 03EL comparison is used in the construction, so
`pushforwardTensorMap` would exist for any natural transformation
`α : (- ⊗ -) ⋙ f^* ⟶ (f^* × f^*) ⋙ (- ⊗ -)`; that the comparison of Stacks 03EL is invertible
enters only in the isomorphism criterion.

The closed-immersion statement is proved over the *two*-field morphism of ringed topoi of
Stacks 01D3 part (2), `AlgebraicGeometry.RingedToposHom`, rather than over the four-field datum
that the canonical map itself is built from. Both inputs it needs — the full-faithfulness half of
Stacks 08M3 (`DCAG.ToposBridge.fullyFaithfulPushforwardModules`) and its essential-image half
(`DCAG.Sheaves.PushforwardEssentialImage.essImage_pushforwardModules_iff_of_isClosedImmersion`)
— are stated for `AlgebraicGeometry.RingedToposHom.pushforwardModules`, the direct image of
Stacks 03D1 followed by restriction of scalars along the direct-image form of the structure map;
`AlgebraicGeometry.RingedToposHom.pushforwardModulesIso` carries them over to the direct image the
Stacks 03D7 adjunction is the adjunction of. The two forms of the structure map being adjunct, a
four-field datum is no more general, and `AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom`
is how a statement about one becomes a statement about the other.

The hypothesis of Stacks 08M0 forces the sections of the two topoi into the same universe, so the
closed-immersion section works at a single section universe, where the rest of the file keeps the
two independent.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
* [Stacks Project, Tag 08M0](https://stacks.math.columbia.edu/tag/08M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open scoped CategoryTheory.Prod

namespace DCAG.ProjectionFormula

section Abstract

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- The projection-formula map of an adjunction `L ⊣ R` together with bifunctors `A` on `C`,
`B` on `D` and a comparison `α : A ⋙ L ⟶ L.prod L ⋙ B`, with the counit in the *second* tensor
factor: the adjoint transpose of

`L (A (H, R G)) ⟶ B (L H, L R G) ⟶ B (L H, G)`,

the first map being `α` and the second the identity of `L H` tensored with the counit at `G`.

`CategoryTheory.adjunctionTensorMap` is the same construction with the counit in the
first factor. -/
def adjunctionTensorMapSnd (H : C) (G : D) :
    A.obj (H, R.obj G) ⟶ R.obj (B.obj (L.obj H, G)) :=
  adj.homEquiv _ _ (α.app (H, R.obj G) ≫ B.map (𝟙 (L.obj H) ×ₘ adj.counit.app G))

/-- Transposing back a map `A (a, b) ≫ adjunctionTensorMapSnd` gives `α` followed by `B (L a, b♭)`,
where `b♭` is the transpose of `b`. -/
private lemma homEquiv_symm_map_comp_adjunctionTensorMapSnd {H H' : C} {X : C} {G' : D}
    (a : H ⟶ H') (b : X ⟶ R.obj G') :
    (adj.homEquiv _ _).symm (A.map (a ×ₘ b) ≫ adjunctionTensorMapSnd adj A B α H' G') =
      α.app (H, X) ≫ B.map (L.map a ×ₘ (adj.homEquiv _ _).symm b) := by
  unfold adjunctionTensorMapSnd
  rw [Adjunction.homEquiv_naturality_left_symm]
  simp only [Functor.comp_obj, Functor.prod_obj, Equiv.symm_apply_apply]
  have ha := α.naturality (a ×ₘ b)
  change L.map (A.map (a ×ₘ b)) ≫ α.app (H', R.obj G') =
    α.app (H, X) ≫ B.map (L.map a ×ₘ L.map b) at ha
  rw [← Category.assoc, ha, Category.assoc, ← Functor.map_comp, Adjunction.homEquiv_counit]
  congr 2
  ext <;> simp

/-- The projection-formula map with the counit in the second factor is natural in both
arguments. -/
lemma adjunctionTensorMapSnd_natural {H H' : C} {G G' : D} (k : H ⟶ H') (g : G ⟶ G') :
    A.map (k ×ₘ R.map g) ≫ adjunctionTensorMapSnd adj A B α H' G' =
      adjunctionTensorMapSnd adj A B α H G ≫ R.map (B.map (L.map k ×ₘ g)) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [homEquiv_symm_map_comp_adjunctionTensorMapSnd, Adjunction.homEquiv_naturality_right_symm]
  unfold adjunctionTensorMapSnd
  simp only [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Category.assoc,
    ← Functor.map_comp]
  congr 2
  ext
  · simp
  · exact adj.counit.naturality g

end Abstract

end DCAG.ProjectionFormula

end
