/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/ResolutionIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.KFlat.Resolution
public import Preliminaries.CohomologyOnSites.KFlat.TensorPreservesQuasiIso
import Preliminaries.Tags.StacksAttribute

/-!
# A quasi-isomorphism of K-flat complexes stays one after tensoring with anything

Let `(C, O)` be a ringed site and `α : P ⟶ Q` a quasi-isomorphism of K-flat complexes of
`O`-modules. Then for *every* complex `F` of `O`-modules the induced map
`Tot(F ⊗_O α)` is a quasi-isomorphism, and likewise `Tot(α ⊗_O F)`. This is Stacks 06YT; it
is what makes the derived tensor product independent of the chosen K-flat resolution.

The proof is the one in the source. Choose a K-flat resolution `r : M ⟶ F` (Stacks 06YS) and
consider the square

```
Tot(M ⊗ P) --> Tot(M ⊗ Q)
    |              |
Tot(F ⊗ P) --> Tot(F ⊗ Q)
```

whose horizontal maps are `Tot(1 ⊗ α)` and whose vertical maps are `Tot(r ⊗ 1)`. The top
horizontal map is a quasi-isomorphism because `M` is K-flat, and both vertical maps are
quasi-isomorphisms because `P` and `Q` are — all three by Stacks 06YP. Hence so is the bottom
horizontal map.

## Main results

* `DCAG.SheafOfModules.quasiIso_tensorComplex_map_app_of_kFlat`: `Tot(α ⊗ F)` is a
  quasi-isomorphism.

## Implementation notes

The square commutes because `HomologicalComplex.mapBifunctorMap` is functorial in the pair of
morphisms (`HomologicalComplex.mapBifunctorMap_comp`), both composites being
`Tot(r ⊗ α)`. The cancellation of the left vertical map is Mathlib's
`_root_.quasiIso_iff_comp_left`.

The object universe of the site is independent of its morphism and section universes, as in
`DCAG.SheafOfModules.exists_kFlat_quasiIso`, from which the K-flat resolution comes.

## References

* [Stacks Project, Tag 06YT](https://stacks.math.columbia.edu/tag/06YT)
* [Stacks Project, Tag 06YP](https://stacks.math.columbia.edu/tag/06YP)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c u

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- If a square of chain maps commutes and three of its sides are quasi-isomorphisms, so is the
fourth. -/
private theorem quasiIso_of_comp_eq_comp {V : Type*} [Category V] [Abelian V]
    {K L M N : CochainComplex V ℤ} (a : K ⟶ L) (u : K ⟶ M) (v : M ⟶ N) {b : L ⟶ N}
    (h : a ≫ b = u ≫ v) [QuasiIso a] [QuasiIso u] [QuasiIso v] : QuasiIso b := by
  have : QuasiIso (a ≫ b) := by
    rw [h]
    infer_instance
  exact (_root_.quasiIso_iff_comp_left a b).1 this

/-- Stacks 06YT in the `DCAG.SheafOfModules.Tensor.tensorComplex` spelling, mirror image: the
quasi-isomorphism `α` of K-flat complexes sits in the left tensor slot. -/
@[stacks 06YT "left tensor factor, tensorComplex spelling"]
theorem quasiIso_tensorComplex_map_app_of_kFlat
    {P Q : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (α : P ⟶ Q) (hα : QuasiIso α) (hP : IsKFlat X.O P) (hQ : IsKFlat X.O Q)
    (F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    QuasiIso (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map α).app F) := by
  obtain ⟨M, r, hM, hr⟩ := exists_kFlat_quasiIso X F
  have := IsKFlat.quasiIso_tensorComplex_map_app X.O M hM α hα
  have := IsKFlat.quasiIso_tensorComplex_obj_map X.O Q hQ r hr
  have := IsKFlat.quasiIso_tensorComplex_obj_map X.O P hP r hr
  exact quasiIso_of_comp_eq_comp _ _ _
    (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map α).naturality r)

end DCAG.SheafOfModules

end
