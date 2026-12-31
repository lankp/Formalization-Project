/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorAlgebraSliceRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestrictionExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Morphisms from an exterior algebra are local on the site
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe t a v u

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M : SheafOfModules.{a} R} {A B : GradedAlgebra.{t, a} R}

/-- The restriction to `U` of a morphism `M ⟶ A_1`. -/
abbrev genOver (ι : M ⟶ A.piece 1) (U : C) : M.over U ⟶ (A.over U).piece 1 :=
  _root_.SheafOfModules.Hom.over ι U

/-- The restriction to `U` of a homomorphism of sheaves of graded algebras. -/
def UnitalHom.over (g : UnitalHom A B) (U : C) : UnitalHom (A.over U) (B.over U) where
  app n := _root_.SheafOfModules.Hom.over (g.app n) U
  map_mul i j V x y := g.map_mul i j (op V.unop.left) x y
  map_one V := g.map_one (op V.unop.left)

/-- The components of `g.over U` are the restrictions of those of `g`. -/
@[simp] theorem UnitalHom.over_app (g : UnitalHom A B) (U : C) (n : ℤ) :
    (g.over U).app n = _root_.SheafOfModules.Hom.over (g.app n) U := rfl

/-- If the values of `ι` square to zero, then so do those of its restriction to `U`. -/
theorem SquareZero.over {ι : M ⟶ A.piece 1} (h : SquareZero ι) (U : C) :
    SquareZero (A := A.over U) (genOver ι U) :=
  fun V s ↦ h (op V.unop.left) s

/-- If the values of the restrictions of `ι` to a covering square to zero, then so do those of `ι`.
-/
theorem SquareZero.of_coversTop {ι : M ⟶ A.piece 1} {I : Type*} {V : I → C}
    (hV : J.CoversTop V)
    (h : ∀ i, SquareZero (A := A.over (V i)) (genOver ι (V i))) : SquareZero ι := by
  intro U s
  refine (A.piece (1 + 1)).isSheaf.isSeparated _ _ (hV.cover U.unop).2 _ _ ?_
  rintro W f ⟨i, ⟨b⟩⟩
  refine Eq.trans ((A.mul 1 1).naturality f.op _ _) (Eq.trans ?_ (map_zero _).symm)
  exact Eq.trans
    (congrArg (fun z ↦ (A.mul 1 1).app (op W) z z)
      (PresheafOfModules.naturality_apply ι.val f.op s).symm)
    (h i (op (Over.mk b)) (M.val.map f.op s))

variable {P : ∀ D : GradedAlgebra.{t, a} R, (M ⟶ D.piece 1) → Prop}

/-- The homomorphism from a universal graded algebra commutes with restriction to `U`. -/
theorem IsUniversal.desc_over {ι : M ⟶ A.piece 1} (hA : IsUniversal P A ι)
    {U : C} {P' : ∀ D : GradedAlgebra.{t, a} (R.over U), (M.over U ⟶ D.piece 1) → Prop}
    (hAU : IsUniversal P' (A.over U) (genOver ι U))
    (κ : M ⟶ B.piece 1) (hκ : P B κ) (hκU : P' (B.over U) (genOver κ U)) :
    (hA.desc B κ hκ).over U = hAU.desc (B.over U) (genOver κ U) hκU :=
  hAU.desc_unique _ _ _ <| by
    have h := congrArg (fun f ↦ (_root_.SheafOfModules.overFunctor.{a} R U).map f)
      (hA.desc_extends B κ hκ)
    simpa [UnitalHom.over, genOver] using h

/-- The homomorphism from an exterior algebra commutes with restriction to `U`. -/
theorem IsExteriorAlgebra.desc_over {ι : M ⟶ A.piece 1} (hA : IsExteriorAlgebra A ι) {U : C}
    (hAU : IsExteriorAlgebra (A.over U) (genOver ι U))
    (κ : M ⟶ B.piece 1) (hκ : SquareZero κ) :
    (hA.desc B κ hκ).over U = hAU.desc (B.over U) (genOver κ U) (hκ.over U) :=
  IsUniversal.desc_over hA hAU κ hκ (hκ.over U)

/-- A homomorphism that is an isomorphism in degree `n` on a covering is one. -/
theorem UnitalHom.isIso_app_of_coversTop (g : UnitalHom A B) {I : Type*} {V : I → C}
    (hV : J.CoversTop V) (n : ℤ) (h : ∀ i, IsIso ((g.over (V i)).app n)) :
    IsIso (g.app n) :=
  DCAG.SheafOfModules.isIso_of_isIso_overFunctor_map hV _ h

/-- The homomorphism from an exterior algebra is an isomorphism if it is so on a covering. -/
theorem IsExteriorAlgebra.isIso_desc_app_of_coversTop {ι : M ⟶ A.piece 1}
    (hA : IsExteriorAlgebra A ι) (κ : M ⟶ B.piece 1) (hκ : SquareZero κ)
    {I : Type*} {V : I → C} (hV : J.CoversTop V)
    (hAV : ∀ i, IsExteriorAlgebra (A.over (V i)) (genOver ι (V i)))
    (hBV : ∀ i, IsExteriorAlgebra (B.over (V i)) (genOver κ (V i))) (n : ℤ) :
    IsIso ((hA.desc B κ hκ).app n) :=
  UnitalHom.isIso_app_of_coversTop _ hV n fun i ↦ by
    rw [hA.desc_over (hAV i) κ hκ]
    exact ((hAV i).pieceIso (hBV i) n).isIso_hom

end SheafOfModules.GradedAlgebra
