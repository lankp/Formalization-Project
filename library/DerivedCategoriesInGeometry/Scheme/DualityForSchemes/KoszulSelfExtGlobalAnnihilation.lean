/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtGlobalAnnihilation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtGlobal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtGlobalGeneration

/-!
# The sheaf of ideals annihilates the self-Ext sheaves of the quotient

Let `Y` be a ringed space, `𝓘 ⊆ O_Y` a Koszul-regular sheaf of ideals and `Q` a K-injective
resolution of `O_Y/𝓘`. Then `𝓘` annihilates every homogeneous piece of the composition-product
algebra of `Q`.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.smul_globalHomologyPiece_eq_zero_of_le`: the statement
  over an open contained in the open of a Koszul presentation.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.smul_globalHomologyPiece_eq_zero`: the statement over
  every open of `Y`.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

open DCAG.Sites DCAG.SheafOfModules DCAG.RegularSequence
open DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.RingedSpace
open _root_.SheafOfModules.GradedAlgebra

attribute [local instance] HasDerivedCategory.standard

variable {Y : RingedSpace.{u, u}} (J : (structureSheafModule Y).Submodule)
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier,
    HasSheafify ((Opens.grothendieckTopology Y.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier,
    ((Opens.grothendieckTopology Y.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier, HasSheafify (Opens.grothendieckTopology ↥V) AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier,
    (Opens.grothendieckTopology ↥V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier, HasWeakSheafify (Opens.grothendieckTopology ↥V) CommRingCat.{u}]
  [∀ V : Opens Y.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology Y.carrier).over V) CommRingCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology Y.carrier) CommRingCat.{u}]
  (Q : CochainComplex (_root_.SheafOfModules.{u}
    (structureSheafRing Y)) ℤ) (hQ : Q.IsKInjective)
  (e : DerivedCategory.Q.obj
      ((single (_root_.SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ) 0).obj (cokernel J.ι)) ≅
    DerivedCategory.Q.obj Q)

omit [∀ V : Opens Y.carrier,
    HasSheafify ((Opens.grothendieckTopology Y.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier,
    ((Opens.grothendieckTopology Y.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier, HasSheafify (Opens.grothendieckTopology ↥V) AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier,
    (Opens.grothendieckTopology ↥V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens Y.carrier, HasWeakSheafify (Opens.grothendieckTopology ↥V) CommRingCat.{u}]
  [∀ V : Opens Y.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology Y.carrier).over V) CommRingCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology Y.carrier) CommRingCat.{u}] in
/-- Annihilation of a homogeneous piece over an open is carried along an equality of opens. -/
theorem smul_globalHomologyPiece_eq_zero_of_eq_open (n : ℤ) {A W : Opens Y.carrier}
    (hAW : A = W)
    (h : ∀ b : (structureSheafRing Y).obj.obj (op A), b ∈ J.obj (op A) →
      ∀ m : ((globalHomologyGradedAlgebra Q).piece n).val.obj (op A), b • m = 0)
    (b : (structureSheafRing Y).obj.obj (op W)) (hb : b ∈ J.obj (op W))
    (m : ((globalHomologyGradedAlgebra Q).piece n).val.obj (op W)) : b • m = 0 := by
  subst hAW
  exact h b hb m

include hQ e in
omit [∀ V : Opens Y.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology Y.carrier).over V) CommRingCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology Y.carrier) CommRingCat.{u}] in
/-- Over an open contained in the open of a Koszul presentation, the sheaf of ideals
annihilates every homogeneous piece of the composition-product algebra of `Q`. -/
theorem smul_globalHomologyPiece_eq_zero_of_le (d : KoszulPresentation Y J) (n : ℤ)
    (W : Opens Y.carrier) (hW : W ≤ d.U)
    (b : (structureSheafRing Y).obj.obj (op W)) (hb : b ∈ J.obj (op W))
    (m : ((globalHomologyGradedAlgebra Q).piece n).val.obj (op W)) : b • m = 0 := by
  have : QuasiIso (koszulChainData (koszulHomOfSections (openSubspace d.U).sheaf
      fun j ↦ sectionOnRestriction Y d.U (d.f j))).augmentation :=
    quasiIso_koszulChainData_augmentation _
      (quasiIso_koszulAugmentation_restrict Y d.U d.f d.koszulExact)
  refine smul_globalHomologyPiece_eq_zero_of_eq_open J Q n
    (A := (d.U.overEquivalence.inverse.obj
      (d.U.overEquivalence.functor.obj (Over.mk (homOfLE hW)))).left) ?_ ?_ b hb m
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨⟨x, hW hx⟩, hx, rfl⟩⟩
    obtain ⟨y, hy, rfl⟩ := hx
    exact hy
  · intro c hc t
    refine smul_openSubspaceGradedAlgebra_piece_eq_zero d.U d.f
      (koszulChainData (koszulHomOfSections (openSubspace d.U).sheaf
        fun j ↦ sectionOnRestriction Y d.U (d.f j)))
      J.ι (sectionIdeal_sliceIdealOfSections_eq d.U d.f J d.generated) Q hQ e n
      (op (d.U.overEquivalence.functor.obj (Over.mk (homOfLE hW)))) c ?_ t
    have hker := kerIdeal_quotientRingHom (koszulOpenSubspaceIdeal d.U d.f)
    refine (SheafOfModules.mem_kerIdeal (quotientRingHom (koszulOpenSubspaceIdeal d.U d.f))
      (op (d.U.overEquivalence.functor.obj (Over.mk (homOfLE hW)))) c).mp ?_
    rw [hker]
    refine (sectionIdeal_idealOfHom_koszulHomOfSections d.U d.f
      (op (d.U.overEquivalence.functor.obj (Over.mk (homOfLE hW))))).ge ?_
    rw [sectionIdeal_sliceIdealOfSections_eq_obj d.U d.f J d.generated]
    exact hc

include hQ e in
omit [∀ V : Opens Y.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology Y.carrier).over V) CommRingCat.{u}] in
/-- The sheaf of ideals annihilates every homogeneous piece of the composition-product algebra
of `Q`, over every open of `Y`, for a Koszul-regular sheaf of ideals. -/
theorem smul_globalHomologyPiece_eq_zero (hJ : IsKoszulRegularIdealSheaf Y J) (n : ℤ)
    (W : (Opens Y.carrier)ᵒᵖ)
    (b : (structureSheafRing Y).obj.obj W)
    (hb : b ∈ RingHom.ker ((quotientRingHom J).hom.app W).hom)
    (m : ((globalHomologyGradedAlgebra Q).piece n).val.obj W) : b • m = 0 := by
  have hbJ : b ∈ J.obj W := by
    have h := (SheafOfModules.mem_kerIdeal (quotientRingHom J) W b).mpr hb
    rwa [kerIdeal_quotientRingHom J] at h
  refine eq_zero_of_locally_eq_zero (b • m)
    (S := { arrows := fun V _ ↦ ∃ d : KoszulPresentation Y J, V ≤ d.U
            downward_closed := fun {_ _ _} hd g ↦ hd.imp fun _ h ↦ le_trans (leOfHom g) h })
    ((Opens.mem_grothendieckTopology _).mpr fun y hy ↦ ?_) (fun {V} g hg ↦ ?_)
  · obtain ⟨d, hyd⟩ :=
      Opens.mem_iSup.mp ((iSup_koszulPresentation_eq_top J hJ).ge (Opens.mem_top y))
    exact ⟨W.unop ⊓ d.U, homOfLE inf_le_left, ⟨d, inf_le_right⟩, ⟨hy, hyd⟩⟩
  · obtain ⟨d, hVd⟩ := hg
    rw [PresheafOfModules.map_smul]
    exact smul_globalHomologyPiece_eq_zero_of_le J Q hQ e d n V hVd _
      (J.toSubmodule.map_mem g.op hbJ) _

end DCAG.AlgebraicGeometry.RegularIdealSheaf
