/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SymmetricAlgebraSheafQuasicoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.KernelIdealSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SymmetricAlgebraSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDirectSums
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.IdealSheafPowers
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPullbackCommutative
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# Quasi-coherence of the graded pieces of the symmetric algebra on an algebraic space

`AlgebraicGeometry.Space.symmetricAlgebraSheaf` sends a sheaf of modules `ℱ` on the small étale site
of an algebraic space `W` to the sheaf of commutative `𝒪_W`-algebras `Sym(ℱ)`.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isZero`: a zero `𝒪_X`-module is quasi-coherent.
* `AlgebraicGeometry.Space.isZero_symmetricAlgebra_piece_of_neg` and
  `isQuasicoherentOnSite_symmetricAlgebra_piece_of_neg`: the pieces of `Sym(ℱ)` in negative degrees
  are zero, hence quasi-coherent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### A zero module is quasi-coherent -/

section Zero

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- A zero `𝒪_X`-module on the small étale site of an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_isZero {M : Modules.{u, u} B S hS X hX} (h : IsZero M) :
    M.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isColimit_cofan B S hS X hX
    (Cofan.mk (f := fun _ : PEmpty.{u + 1} ↦ M) M fun i ↦ i.elim)
    (Cofan.IsColimit.mk _ (fun s ↦ h.to_ s.pt) (fun _ i ↦ i.elim)
      fun _ _ _ ↦ h.eq_of_src _ _)
    fun i ↦ i.elim

end Zero

/-! ### The negative-degree pieces of `Sym(ℱ)` -/

section Sym

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W : AlgebraicSpaces B S hS) (F : SheafOfModules.{u} (structureRingSheaf B S hS W))

/-- Coproducts of presheaves of modules on the small étale site, supplied directly: instance
search for them times out. -/
private instance (priority := high) hasColimitsOfShape_discrete_symAlgSheafQcoh (J : Type) :
    HasColimitsOfShape (Discrete J) (PresheafOfModules.{u} (structureRingSheaf B S hS W).obj) :=
  PresheafOfModules.hasColimitsOfShape _ _

private instance (priority := high) hasCoproduct_piece_symAlgSheafQcoh :
    HasCoproduct fun n : ℤ ↦ (symmetricAlgebra B S hS W F).piece n :=
  inferInstance

/-- `Sym(ℱ)` has no nonzero piece in a negative degree. -/
theorem isZero_symmetricAlgebra_piece_of_neg (n : ℤ) (hn : n < 0) :
    IsZero ((symmetricAlgebra B S hS W F).piece n) :=
  @PresheafOfModules.isZero_symmetricAlgebraSheafify_piece.{u, u + 1, u, u} _ _
    (SmallEtale.topology B S hS W.1) (structureSheaf B S hS W.1 W.2).obj
    (structureRingSheaf B S hS W) (𝟙 _) (isLocallyInjective_id_structureRingSheaf B S hS W)
    (isLocallySurjective_id_structureRingSheaf B S hS W)
    (wEqualsLocallyBijective_smallEtale B S hS W) (hasWeakSheafify_smallEtale B S hS W) F.val
    n hn

/-- The pieces of `Sym(ℱ)` in negative degrees are quasi-coherent, being zero. -/
theorem isQuasicoherentOnSite_symmetricAlgebra_piece_of_neg (n : ℤ) (hn : n < 0) :
    ((symmetricAlgebra B S hS W F).piece n).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isZero B S hS W.1 W.2
    (isZero_symmetricAlgebra_piece_of_neg B S hS W F n hn)

/-- Quasi-coherence of every piece of `Sym(ℱ)` in a non-negative degree gives it in every integer
degree: the remaining degrees are negative, where the piece is zero. -/
theorem isQuasicoherentOnSite_symmetricAlgebra_piece
    (h : ∀ k : ℕ, ((symmetricAlgebra B S hS W F).piece (k : ℤ)).IsQuasicoherentOnSite)
    (n : ℤ) : ((symmetricAlgebra B S hS W F).piece n).IsQuasicoherentOnSite := by
  rcases lt_or_ge n 0 with hn | hn
  · exact isQuasicoherentOnSite_symmetricAlgebra_piece_of_neg B S hS W F n hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact h k

end Sym

end AlgebraicGeometry.Space
