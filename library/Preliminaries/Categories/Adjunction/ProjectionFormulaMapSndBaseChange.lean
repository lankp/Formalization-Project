/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/ProjectionFormulaMapSndBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula

/-!
# The projection-formula map with the counit in the second factor and base change

For a square of categories whose horizontal functors `Lf`, `Lf'` have right adjoints `Rf`,
`Rf'`, whose composites are identified with one functor, and for bifunctors on the four corners
with compatible comparisons (`DCAG.AffineProjectionFormula.TensorComparisonCompatible`), the
map `CategoryTheory.adjunctionTensorMapSnd` `A(H, Rf G) ⟶ Rf(B(Lf H, G))` is
compatible with the base change map `Lg Rf ⟶ Rf' Lg'`. This is the mirror image of
`DCAG.AffineProjectionFormula.adjunctionTensorMap_baseChange_square`.

## Main results

* `DCAG.AffineProjectionFormula.adjunctionTensorMapSnd_baseChange_square`
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace DCAG.AffineProjectionFormula

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Lg' : T ⥤ T'} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  (A : S × S ⥤ S) (A' : S' × S' ⥤ S') (B : T × T ⥤ T) (B' : T' × T' ⥤ T')
  (αf : A ⋙ Lf ⟶ Lf.prod Lf ⋙ B) (αf' : A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ B')
  (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A') (αg' : B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ B')

/-- The projection formula map with the counit in the second factor is compatible with base change.
This is the diagram of [Stacks, Tag 0E48] with the two factors exchanged. -/
theorem adjunctionTensorMapSnd_baseChange_square (H : S) (G : T)
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' H (Rf.obj G)) :
    αg.app (H, Rf.obj G) ≫
        A'.map (𝟙 (Lg.obj H) ×ₘ DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef G) ≫
          adjunctionTensorMapSnd adjf' A' B' αf' (Lg.obj H) (Lg'.obj G) =
      Lg.map (adjunctionTensorMapSnd adjf A B αf H G) ≫
        DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef (B.obj (Lf.obj H, G)) ≫
          Rf'.map (αg'.app (Lf.obj H, G) ≫
            B'.map ((squareCompositeIso eg ef).inv.app H ×ₘ 𝟙 (Lg'.obj G))) := by
  rw [TensorComparisonCompatible] at hsq
  let b := DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef G
  have h1 : Lf'.map (A'.map (𝟙 (Lg.obj H) ×ₘ b)) ≫ αf'.app (Lg.obj H, Rf'.obj (Lg'.obj G)) =
      αf'.app (Lg.obj H, Lg.obj (Rf.obj G)) ≫ B'.map (𝟙 (Lf'.obj (Lg.obj H)) ×ₘ Lf'.map b) := by
    simpa using αf'.naturality (X := (Lg.obj H, Lg.obj (Rf.obj G)))
      (Y := (Lg.obj H, Rf'.obj (Lg'.obj G))) (𝟙 (Lg.obj H) ×ₘ b)
  have h2 : Lf'.map (Lg.map (adjunctionTensorMapSnd adjf A B αf H G)) ≫
      (squareCompositeIso eg ef).hom.app _ = (squareCompositeIso eg ef).hom.app _ ≫
        Lg'.map (Lf.map (adjunctionTensorMapSnd adjf A B αf H G)) :=
    (squareCompositeIso eg ef).hom.naturality _
  have h3 : Lg'.map (B.map (𝟙 (Lf.obj H) ×ₘ adjf.counit.app G)) ≫ αg'.app (Lf.obj H, G) =
      αg'.app (Lf.obj H, Lf.obj (Rf.obj G)) ≫
        B'.map (𝟙 (Lg'.obj (Lf.obj H)) ×ₘ Lg'.map (adjf.counit.app G)) := by
    simpa using αg'.naturality (X := (Lf.obj H, Lf.obj (Rf.obj G))) (Y := (Lf.obj H, G))
      (𝟙 (Lf.obj H) ×ₘ adjf.counit.app G)
  refine (adjf'.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    map_adjunctionTensorMapSnd_comp_counit,
    Adjunction.counit_naturality, Adjunction.counit_naturality_assoc,
    map_baseChangeMap_comp_counit_assoc]
  conv_lhs => rw [reassoc_of% h1, ← Functor.map_comp, prod_comp, Category.comp_id,
    map_baseChangeMap_comp_counit]
  conv_rhs => rw [reassoc_of% h2, ← Functor.map_comp_assoc,
    map_adjunctionTensorMapSnd_comp_counit, Functor.map_comp, Category.assoc,
    reassoc_of% h3, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp,
    ← reassoc_of% hsq, ← Functor.map_comp, prod_comp, Iso.hom_inv_id_app]
  rfl

end DCAG.AffineProjectionFormula

end
