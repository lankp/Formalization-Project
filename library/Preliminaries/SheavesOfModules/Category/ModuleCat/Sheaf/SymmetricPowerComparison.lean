/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification

/-!
# Products of sections of degree one, and sheafification of a sheaf of modules

## Main definitions

* `SheafOfModules.sheafifySectionsIso`: the sheafification of a sheaf of modules is itself.

## Main results

* `SheafOfModules.GradedAlgebra.UnitalHom.app_homogeneousProd`: a unital homomorphism of sheaves of
  graded algebras preserves products of sections of degree one.
* `SheafOfModules.sheafifySectionsIso_hom_unit`: the isomorphism `sheafifySectionsIso` is inverse to
  the morphism into the sheafification.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Sheaf

universe v u w

namespace SheafOfModules.GradedAlgebra

/-! ### Ordered products of degree-one sections and unital homomorphisms -/

section ProdHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}} {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)}

/-- The product of sections of fixed degrees depends only on the sections. -/
theorem mul_congr (i j : ℤ) (X : Cᵒᵖ) {u u' : (A.piece i).val.obj X}
    {v v' : (A.piece j).val.obj X} (hu : u = u') (hv : v = v') :
    (A.mul i j).app X u v = (A.mul i j).app X u' v' := by rw [hu, hv]

/-- A unital homomorphism of sheaves of graded algebras preserves products of sections of degree
one. -/
theorem UnitalHom.app_homogeneousProd (g : UnitalHom A B) (X : Cᵒᵖ) (n : ℕ)
    (z : Fin n → (A.piece 1).val.obj X) :
    (g.app (n : ℤ)).val.app X (A.toPresheafGradedAlgebra.homogeneousProd X n z) =
      B.toPresheafGradedAlgebra.homogeneousProd X n
        fun i ↦ (g.app 1).val.app X (z i) := by
  induction n with
  | zero => exact g.map_one X
  | succ n ih =>
      change (g.app ((n : ℤ) + 1)).val.app X ((A.mul (n : ℤ) 1).app X _ _) = _
      exact (g.map_mul (n : ℤ) 1 X _ _).trans (congrArg
        (fun y ↦ (B.mul (n : ℤ) 1).app X y ((g.app 1).val.app X (z (Fin.last n))))
        (ih fun i ↦ z i.castSucc))

end ProdHom

end SheafOfModules.GradedAlgebra

namespace SheafOfModules

/-! ### The comparison morphism of Tag 01CG becomes an isomorphism -/

section Sheafification

open PresheafOfModules CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

variable (M : SheafOfModules.{w} (toRingCat J Osharp))

/-- The sheafification of a sheaf of modules is itself. -/
noncomputable def sheafifySectionsIso :
    (moduleSheafification J (𝟙 Osharp.obj)).obj M.val ≅ M :=
  (asIso ((sheafificationAdjunction (toRingCatMap J (𝟙 Osharp.obj))).counit)).app M

/-- The isomorphism `sheafifySectionsIso` is inverse to the morphism into the sheafification. -/
theorem sheafifySectionsIso_hom_unit (X : Cᵒᵖ) (m : M.val.obj X) :
    (sheafifySectionsIso M).hom.val.app X
        (Hom.app (sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) M.val) X m) = m :=
  PresheafOfModules.hom_congr_apply
    ((sheafificationAdjunction (toRingCatMap J (𝟙 Osharp.obj))).right_triangle_components M) X m

end Sheafification

end SheafOfModules
