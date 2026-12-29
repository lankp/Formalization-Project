/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SymmetricAlgebraSheafQuasicoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafUnderlyingModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDirectSums
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentImpliesCartesian
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.NormalConeOfImmersion

/-!
# Quasi-coherence of the symmetric algebra sheaf on an algebraic space

`AlgebraicGeometry.Space.symmetricAlgebraSheaf` sends a sheaf of modules `ℱ` on the small étale
site of an algebraic space `W` to the sheaf of commutative `𝒪_W`-algebras `Sym(ℱ)`. This file
reduces its quasi-coherence, Stacks 01CL for `Sym`, to the quasi-coherence of the individual
pieces `Symⁿ(ℱ)` in the degrees `n ≥ 0`: the module underlying `Sym(ℱ)` is the coproduct
`∐_{n ∈ ℤ} Symⁿ(ℱ)`, the pieces in negative degrees are zero, and on the small étale site of an
algebraic space a coproduct of quasi-coherent modules, over an index type of any universe, is
quasi-coherent, since there quasi-coherence is equivalent to the base change criterion of
Stacks 03DX(2).

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isZero`: a zero `𝒪_X`-module is
  quasi-coherent.
* `AlgebraicGeometry.Space.isZero_symmetricAlgebra_piece_of_neg` and
  `isQuasicoherentOnSite_symmetricAlgebra_piece_of_neg`: the pieces of `Sym(ℱ)` in negative
  degrees are zero, hence quasi-coherent.

## Implementation notes

### The coproduct half of Stacks 01CL on the small étale site

Stacks 01CL opens by warning that an infinite direct sum of quasi-coherent modules need not be
quasi-coherent, and the scheme-level development accordingly asks for one covering family
presenting every homogeneous piece at once
(`SheafOfModules.TensorExteriorSymmetricAlgebras.isQuasicoherent_symmetricAlgebraSheaf`).  On the
small étale site of an algebraic space that uniformity is not needed, because the direct-sum
clause of Stacks 03M1 is available there outright: quasi-coherence is *equivalent* to the base
change criterion, by
`AlgebraicGeometry.Space.SmallEtale.isQuasicoherentOnSite_iff_isCartesianOnAffineCharts`, which
is Stacks 03DX(2) and carries no hypothesis, and cartesianness on affine charts passes to a
coproduct over an index type of any universe.  That is
`AlgebraicGeometry.Space.isQuasicoherentOnSite_sigma_of_iff_isCartesianOnAffineCharts`, and no
refinement of coverings
is involved, so the `ℤ`-indexed coproduct is as good as a finite one.

### The identification of the underlying module

This is assembled from `DCAG.GradedAlgebra.directSumIsoUnderlyingModule`, which presents the
module underlying an ungraded realization as the sheafification of the objectwise direct sum of
the homogeneous pieces, and `DCAG.sheafifyDirectSumIso`, which identifies that sheafification
with the coproduct.  The ungraded realization of a graded algebra *is* the sheafification of its
total presheaf (`DCAG.GradedAlgebra.totalSheaf`), and the commutative lift of
`AlgebraicGeometry.Space.gradedAlgebraSheaf` keeps the carrier, so
`AlgebraicGeometry.Space.AlgebraSheaf.ringSheafOfSite (symmetricAlgebraSheaf B S hS W F)` is the
ungraded sheaf of `AlgebraicGeometry.Space.symmetricAlgebra` on the nose and the comparison
morphism `AlgebraicGeometry.Space.symRingUnit` is the sheafification unit itself; its
compatibility with the structure maps is therefore `rfl`.  Correspondingly the local injectivity
and local surjectivity of that unit are read off
`CategoryTheory.GrothendieckTopology.W_toSheafify` at `RingCat` directly, with no detour through
`CommRingCat`.

## References

* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### A zero module is quasi-coherent -/

section Zero

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- A zero `𝒪_X`-module on the small étale site of an algebraic space is quasi-coherent.

A zero object is the coproduct of the empty family, and a coproduct of quasi-coherent modules is
quasi-coherent there by
`AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isColimit_cofan`, whose hypothesis is
Stacks 03DX(2) and holds with nothing assumed.  The index type of that statement is free, so the
empty family in the universe of the site is allowed. -/
theorem isQuasicoherentOnSite_of_isZero {M : Modules.{u, u} B S hS X hX} (h : IsZero M) :
    M.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isColimit_cofan B S hS X hX
    (SmallEtale.isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS X hX)
    (Cofan.mk (f := fun _ : PEmpty.{u + 1} => M) M fun i => i.elim)
    (Cofan.IsColimit.mk _ (fun s => h.to_ s.pt) (fun _ i => i.elim)
      fun _ _ _ => h.eq_of_src _ _)
    fun i => i.elim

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
    HasCoproduct fun n : ℤ => (symmetricAlgebra B S hS W F).piece n :=
  inferInstance

/-- `Sym(ℱ)` has no nonzero piece in a negative degree.  This is
`PresheafOfModules.isZero_symmetricAlgebraSheafify_piece` instantiated at the small étale site of
an algebraic space. -/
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

/-- Quasi-coherence of every piece of `Sym(ℱ)` in a non-negative degree gives it in every
integer degree: the remaining degrees are negative, where the piece is zero. -/
theorem isQuasicoherentOnSite_symmetricAlgebra_piece
    (h : ∀ k : ℕ, ((symmetricAlgebra B S hS W F).piece (k : ℤ)).IsQuasicoherentOnSite)
    (n : ℤ) : ((symmetricAlgebra B S hS W F).piece n).IsQuasicoherentOnSite := by
  rcases lt_or_ge n 0 with hn | hn
  · exact isQuasicoherentOnSite_symmetricAlgebra_piece_of_neg B S hS W F n hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact h k

end Sym

end AlgebraicGeometry.Space

end
