/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectImageRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Inverse images of modules and restriction of scalars
-/

@[expose] public section
open CategoryTheory Limits Functor Opposite

namespace DCAG.Sheaves.RingedToposModules

open CategoryTheory Limits Functor Opposite
open CategoryTheory.Functor CategoryTheory.Sheaf
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

section PullbackRestrictScalars

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget RingCat.{ww'})]

/-- Restriction of scalars along `b` and then along `a` is that along `b ∘ a`. -/
lemma restrictScalars_comp {R₁ R₂ R₃ : Sheaf J RingCat.{ww}} (a : R₁ ⟶ R₂) (b : R₂ ⟶ R₃) :
    SheafOfModules.restrictScalars.{ww} b ⋙ SheafOfModules.restrictScalars.{ww} a =
      SheafOfModules.restrictScalars.{ww} (a ≫ b) := rfl

variable [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]

variable [J.HasSheafCompose (forget RingCat.{ww})]
  (J) (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  {S S' : Sheaf K RingCat.{ww'}} (α : S' ⟶ S) (G : SheafOfModules.{ww'} S)

/-- The morphism from the restriction of scalars of the inverse image of `G` to the inverse image of
that of `G`. -/
noncomputable def pullbackModuleObjRestrictScalarsHom :
    (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj (pullbackModuleObj J Φ S G) ⟶
      pullbackModuleObj J Φ S' ((SheafOfModules.restrictScalars α).obj G) := by
  refine ofSheafHom (𝟙 _) ?_ ?_
  · intro X x y
    rfl
  · intro X r x
    exact (moduleSMulObj_restrictScalars α G (Φ ⋙ sectionsFunctor J X) r x).symm

/-- The morphism from the inverse image of the restriction of scalars of `G` to that of the inverse
image of `G`. -/
noncomputable def pullbackModuleObjRestrictScalarsInv :
    pullbackModuleObj J Φ S' ((SheafOfModules.restrictScalars α).obj G) ⟶
      (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj
        (pullbackModuleObj J Φ S G) := by
  refine ofSheafHom (𝟙 _) ?_ ?_
  · intro X x y
    rfl
  · intro X r x
    exact moduleSMulObj_restrictScalars α G (Φ ⋙ sectionsFunctor J X) r x

/-- `pullbackModuleObjRestrictScalarsHom` is the identity on the sheaves of sets. -/
@[simp]
lemma moduleSheafFunctor_map_pullbackModuleObjRestrictScalarsHom :
    (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S')).map
      (pullbackModuleObjRestrictScalarsHom J Φ α G) = 𝟙 _ := rfl

/-- `pullbackModuleObjRestrictScalarsInv` is the identity on the sheaves of sets. -/
@[simp]
lemma moduleSheafFunctor_map_pullbackModuleObjRestrictScalarsInv :
    (Sheaf.moduleSheafFunctor (pullbackRingSheaf J Φ S')).map
      (pullbackModuleObjRestrictScalarsInv J Φ α G) = 𝟙 _ := rfl

/-- The inverse image of `G` with scalars restricted along the inverse image of `α` is the inverse
image of `G` with scalars restricted along `α`. -/
noncomputable def pullbackModuleObjRestrictScalarsIso :
    (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α)).obj (pullbackModuleObj J Φ S G) ≅
      pullbackModuleObj J Φ S' ((SheafOfModules.restrictScalars α).obj G) where
  hom := pullbackModuleObjRestrictScalarsHom J Φ α G
  inv := pullbackModuleObjRestrictScalarsInv J Φ α G
  hom_inv_id := hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun _ _ ↦ rfl)
  inv_hom_id := hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun _ _ ↦ rfl)

/-- `pullbackModuleObjRestrictScalarsIso` is `pullbackModuleObjRestrictScalarsHom`. -/
@[simp]
lemma pullbackModuleObjRestrictScalarsIso_hom :
    (pullbackModuleObjRestrictScalarsIso J Φ α G).hom =
      pullbackModuleObjRestrictScalarsHom J Φ α G := rfl

/-- The inverse image commutes with restriction of scalars. -/
noncomputable def pullbackModuleFunctorRestrictScalarsIso :
    pullbackModuleFunctor J Φ S ⋙
        SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ α) ≅
      SheafOfModules.restrictScalars α ⋙ pullbackModuleFunctor J Φ S' :=
  NatIso.ofComponents (fun G ↦ pullbackModuleObjRestrictScalarsIso J Φ α G)
    (fun _ ↦ hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun _ _ ↦ rfl))

/-- `pullbackModuleFunctorRestrictScalarsIso` at `G` is `pullbackModuleObjRestrictScalarsHom`. -/
@[simp]
lemma pullbackModuleFunctorRestrictScalarsIso_hom_app :
    (pullbackModuleFunctorRestrictScalarsIso J Φ α).hom.app G =
      pullbackModuleObjRestrictScalarsHom J Φ α G :=
  rfl

end PullbackRestrictScalars

section DirectImageRestrictScalars

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  {O O' : Sheaf K RingCat.{w'}} (c : O' ⟶ O)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- A morphism of sheaves of modules and its restriction of scalars agree on the sheaves of sets. -/
lemma moduleSheafFunctor_map_restrictScalars_map {R R' : Sheaf J RingCat.{w}} (u : R ⟶ R')
    {M N : SheafOfModules.{w} R'} (k : M ⟶ N) :
    (Sheaf.moduleSheafFunctor R).map ((SheafOfModules.restrictScalars u).map k) =
      (Sheaf.moduleSheafFunctor R').map k :=
  rfl

end DirectImageRestrictScalars

end DCAG.Sheaves.RingedToposModules
