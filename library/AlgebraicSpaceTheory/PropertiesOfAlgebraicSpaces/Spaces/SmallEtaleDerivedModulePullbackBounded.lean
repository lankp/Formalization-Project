/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedModulePullbackBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree

/-!
# The derived pullback is right t-exact

## Main results

* `AlgebraicGeometry.Space.exists_flat_representative_of_isLE`: an object of `D(𝒪_Y)` without
  cohomology in degrees `> n` is represented by a complex of flat modules in degrees `≤ n`.
* `AlgebraicGeometry.Space.isLE_smallEtaleDerivedModulePullback_obj`: its derived pullback has no
  cohomology in degrees `> n`.

## References

* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- An object of `D(𝒪_Y)` without cohomology in degrees `> n` is represented by a complex of flat
modules in degrees `≤ n`. -/
theorem exists_flat_representative_of_isLE
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (n : ℤ)
    (hE : E.IsLE n) :
    ∃ K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ,
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
        (O := (smallEtaleRingedTopos B S hS Y).O) (K.X i)) ∧
      K.IsStrictlyLE n ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  obtain ⟨M, hMLE, ⟨eM⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE E n
  let Pflat : ObjectProperty (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
    fun F ↦ AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) F
  have _ : Pflat.ContainsZero :=
    ⟨⟨⊥_ _, initialIsInitial.isZero, isFlat_of_isZero B S hS initialIsInitial.isZero⟩⟩
  have hcover : ∀ F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y),
      ∃ (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (_ : Pflat G)
        (g : G ⟶ F), Epi g := by
    intro F
    obtain ⟨G, g, hG, hg⟩ :=
      DCAG.SheafOfModules.FlatCover.exists_epi_from_isFlat_ofSize
        (smallEtaleRingedTopos B S hS Y).O F
    exact ⟨G, hG, g, hg⟩
  obtain ⟨P, g, -, _, hPflat, hPLE⟩ :=
    (CochainComplex.exists_quasiIso_prop Pflat hcover n).1 M
  exact ⟨P, hPflat, hPLE, ⟨asIso (DerivedCategory.Q.map g) ≪≫ eM.symm⟩⟩

/-- For a morphism `f : X ⟶ Y` of algebraic spaces and an object `E` of `D(𝒪_Y)` without cohomology
in degrees `> n`, the derived pullback `Lf^* E` has no cohomology in degrees `> n`. -/
theorem isLE_smallEtaleDerivedModulePullback_obj (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) (n : ℤ)
    (hE : E.IsLE n) : ((smallEtaleDerivedModulePullback B S hS f).obj E).IsLE n := by
  obtain ⟨K, hflat, hKLE, ⟨e⟩⟩ := exists_flat_representative_of_isLE E n hE
  obtain ⟨e'⟩ := nonempty_smallEtaleDerivedModulePullback_obj_Q_iso f K n hflat
  have : CochainComplex.IsStrictlyLE
      ((((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) n :=
    DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom.isStrictlyLE_pullbackComplex
      (smallEtaleRingedToposHom B S hS f) K n
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (e'.symm ≪≫ (smallEtaleDerivedModulePullback B S hS f).mapIso e) n

end AlgebraicGeometry.Space
