/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceExteriorAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUniversalTransport
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Unit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms from the exterior algebra of a sheaf of modules

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

universe v u w

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules
  DCAG.SheafOfModules.SliceSheafification

namespace SheafOfModules

section DescOfSquareZero

open _root_.SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (M : SheafOfModules.{w} (toRingCat J Osharp))
  (A : GradedAlgebra.{w, w} (toRingCat J Osharp)) (gen : M ⟶ A.piece 1)
  (hgen : GradedAlgebra.SquareZero gen)

/-- The homomorphism from the exterior algebra of `M` to `A` that extends `gen`. -/
noncomputable def exteriorDescSq :
    GradedAlgebra.UnitalHom (sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val) A :=
  (isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).desc A
    ((sheafifySectionsIso M).hom ≫ gen)
    (GradedAlgebra.squareZero_comp (sheafifySectionsIso M).hom hgen)

/-- `exteriorDescSq` extends `gen`. -/
theorem exteriorDescSq_gen (X : Cᵒᵖ) (m : M.val.obj X) :
    ((exteriorDescSq M A gen hgen).app 1).val.app X
        ((sectionwiseExteriorAlgebraGen J (𝟙 Osharp.obj) M.val).val.app X
          (Hom.app (sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) M.val) X m)) =
      gen.val.app X m :=
  (SheafOfModules.hom_congr_app_apply
    ((isExteriorAlgebra_sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).desc_extends A
      ((sheafifySectionsIso M).hom ≫ gen)
      (GradedAlgebra.squareZero_comp (sheafifySectionsIso M).hom hgen)) X _).trans
    (congrArg (fun z ↦ gen.val.app X z) (sheafifySectionsIso_hom_unit M X m))

/-- `exteriorDescSq` takes `s_1 ∧ … ∧ s_n` to the product of the `gen(s_i)`. -/
theorem exteriorDescSq_sheafifyUnit_ιMulti (n : ℕ) (X : Cᵒᵖ) (s : Fin n → M.val.obj X) :
    ((exteriorDescSq M A gen hgen).app (n : ℤ)).val.app X
        (Hom.app (sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) (extPow n M.val)) X
          (exteriorPower.ιMulti ((Osharp.obj ⋙ forget₂ _ RingCat).obj X) n s)) =
      A.toPresheafGradedAlgebra.homogeneousProd X n fun i ↦ gen.val.app X (s i) := by
  refine Eq.trans (congrArg
    (fun z ↦ ((exteriorDescSq M A gen hgen).app (n : ℤ)).val.app X z)
    (sheafifyUnit_extPow_ιMulti (𝟙 Osharp.obj) M.val n X s)) ?_
  refine Eq.trans (GradedAlgebra.UnitalHom.app_homogeneousProd
    (exteriorDescSq M A gen hgen) X n _) ?_
  exact congrArg (A.toPresheafGradedAlgebra.homogeneousProd X n)
    (funext fun i ↦ exteriorDescSq_gen M A gen hgen X (s i))

end DescOfSquareZero

section SheafificationHomEquivSymm

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {Rs : Sheaf J RingCat.{w}} (α : R₀ ⟶ Rs.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The morphism from the sheafification that extends `u` is `u` on sections of the presheaf. -/
theorem sheafificationHomEquiv_symm_app {P : PresheafOfModules.{w} R₀}
    {T : SheafOfModules.{w} Rs}
    (u : P ⟶ (SheafOfModules.forget Rs ⋙ PresheafOfModules.restrictScalars α).obj T)
    (X : Cᵒᵖ) (m : P.obj X) :
    ((PresheafOfModules.sheafificationHomEquiv α).symm u).val.app X
        (Hom.app (sheafifyUnit α P) X m) = Hom.app u X m := by
  rw [← PresheafOfModules.sheafificationHomEquiv_app α
    ((PresheafOfModules.sheafificationHomEquiv α).symm u) X m, Equiv.apply_symm_apply]

end SheafificationHomEquivSymm

section SliceUniversal

open _root_.SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (M : SheafOfModules.{w} (toRingCat J Osharp))
  (A : GradedAlgebra.{w, w} (toRingCat J Osharp)) (gen : M ⟶ A.piece 1)
  (hA : GradedAlgebra.IsExteriorAlgebra A gen) (U : C)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]

include hA in
/-- An exterior algebra is zero in negative degrees. -/
theorem exteriorPiece_eq_zero_of_neg {n : ℤ} (hn : n < 0) (X : Cᵒᵖ)
    (y : (A.piece n).val.obj X) : y = 0 := by
  refine Eq.trans (SheafOfModules.hom_congr_app_apply
    (exteriorPieceIso M A gen hA n).inv_hom_id X y).symm ?_
  refine Eq.trans (congrArg (fun z ↦ (exteriorPieceIso M A gen hA n).hom.val.app X z)
    (sectionwiseExteriorAlgebra_piece_eq_zero_of_neg J (𝟙 Osharp.obj) M.val hn X
      ((exteriorPieceIso M A gen hA n).inv.val.app X y))) ?_
  exact map_zero _

end SliceUniversal

end SheafOfModules
