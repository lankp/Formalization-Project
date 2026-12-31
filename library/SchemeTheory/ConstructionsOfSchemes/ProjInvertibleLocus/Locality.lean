/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Trivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.InvertibleLocus

/-!
# Local triviality implies invertibility

A sheaf of modules that is isomorphic to the structure sheaf on the members of a cover is
invertible; the inverse is the dual sheaf ([Stacks, Tag 0FNV]).

## Main results

* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_of_coversTop_iso_unit`: A sheaf of
  modules that is trivial on the members of a covering family is invertible.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_twistingSheaf_of_ratioLocus_eq_top`: If
  `W_d` is all of `Proj 𝒮`, then the twists `𝒪(dn)` are invertible.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_twistingSheaf_of_adjoin_degree_one`:
  Every twist `𝒪(n)` is invertible on `Proj 𝒮` when `𝒮` is generated in degree one.
* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.ratioCover` and
  `DCAG.AlgebraicGeometry.ProjInvertibleLocus.coversTop_ratioCover_iff`: the family of the `D₊(fg)`
  with `deg f = deg g + d`, and the condition that it covers.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 02AD](https://stacks.math.columbia.edu/tag/02AD)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.ProjInvertibleLocus

universe v u

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}}
  {h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪)}
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

variable (𝒪 h𝒪)

/-- A sheaf of modules that is trivial on the members of a covering family is invertible. -/
theorem isInvertible_of_coversTop_iso_unit
    {L : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    {I : Type*} {Y : I → C} (hY : J.CoversTop Y)
    (φ : ∀ i, L.over (Y i) ≅
      SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over (Y
        i))) :
    _root_.DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L :=
  DCAG.SheafOfModules.isInvertible_of_dualBasisOne 𝒪 h𝒪 hY fun i ↦
    DCAG.SheafOfModules.DualBasisOne.ofTrivialization (φ i)

end Site

section Proj

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTrivialization (projRingSheaf)

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

universe w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The standard opens `D₊(fg)` with `deg f = deg g + d`, as a family. -/
def ratioCover (d : ℕ) : (Σ e : ℕ, 𝒮 (e + d) × 𝒮 e) → Opens (ProjectiveSpectrum.top 𝒮) :=
  fun i ↦ ProjectiveSpectrum.basicOpen 𝒮 ((i.2.1 : S) * (i.2.2 : S))

/-- The supremum of the family `ratioCover` is `ProjShared.ratioLocus`. -/
theorem iSup_ratioCover (d : ℕ) :
    (⨆ i, ratioCover 𝒮 d i) = ProjShared.ratioLocus 𝒮 d := by
  rw [ProjShared.ratioLocus, iSup_sigma]
  exact iSup_congr fun _ ↦ iSup_prod

/-- The standard opens `D₊(fg)` with `deg f = deg g + d` cover `Proj 𝒮` if and only if `W_d` is
everything. -/
theorem coversTop_ratioCover_iff (d : ℕ) :
    (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒮)).CoversTop (ratioCover 𝒮 d) ↔
      ProjShared.ratioLocus 𝒮 d = ⊤ := by
  rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover, iSup_ratioCover]
  exact Iff.rfl

/-- If `W_d` is all of `Proj 𝒮`, then the twists `𝒪(dn)` are invertible. See also [EGA, II 2.5.8].
-/
@[ega "II 3.2.5" "Second assertion"]
theorem isInvertible_twistingSheaf_of_ratioLocus_eq_top {d : ℕ}
    (hd : ProjShared.ratioLocus 𝒮 d = ⊤) (n : ℤ) :
    _root_.DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒮).presheaf
      (AlgebraicGeometry.Proj 𝒮).ringCatSheaf.2 (twistingSheaf 𝒮 ((d : ℤ) * n)) :=
  isInvertible_of_coversTop_iso_unit _ _ ((coversTop_ratioCover_iff 𝒮 d).mpr hd)
    fun i ↦ ratioOverIsoUnit 𝒮 i.2.1.2 i.2.2.2 (mul_comm (n : ℤ) (d : ℤ))

/-- Every twist `𝒪(n)` is invertible on `Proj 𝒮` when `𝒮` is generated in degree one. See also
[EGA, II 8.6.4]. -/
theorem isInvertible_twistingSheaf_of_adjoin_degree_one
    (hgen : Algebra.adjoin (𝒮 0) (Set.range fun f : 𝒮 1 ↦ (f : S)) = ⊤) (n : ℤ) :
    _root_.DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒮).presheaf
      (AlgebraicGeometry.Proj 𝒮).ringCatSheaf.2 (twistingSheaf 𝒮 n) := by
  have h := isInvertible_twistingSheaf_of_ratioLocus_eq_top 𝒮
    (ProjShared.ratioLocus_eq_top_of_adjoin_degree_one 𝒮 hgen 1) n
  rwa [Nat.cast_one, one_mul] at h

end Proj

end DCAG.AlgebraicGeometry.ProjInvertibleLocus
