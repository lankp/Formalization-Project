/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulChainDataAugmentation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtGluingChain
public import Preliminaries.ModulesOnSites.Sheaf.SliceExteriorAlgebraSheafification
public import SchemeTheory.Divisors.KoszulUnitCover

/-!
# The self-Ext algebra of a Koszul-regular quotient, for a resolution on the whole space

Let `Y` be a ringed space, `𝓘 ⊆ O_Y` a Koszul-regular sheaf of ideals, `O_X = O_Y/𝓘` and `Q` a
K-injective resolution of `O_X`. The comparison `⋀ⁿ(Ext¹(O_X, O_X)) ⟶ Extⁿ(O_X, O_X)` for the
composition-product algebra of `Q` over `O_X` is an isomorphism in every degree `n`
([Stacks, Tag 0BQY]).

## Main definitions

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.KoszulPresentation`: an open of `Y` with a sequence of
  sections generating `𝓘` over it whose Koszul complex is acyclic in positive degrees.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.iSup_koszulPresentation_eq_top`,
  `DCAG.AlgebraicGeometry.RegularIdealSheaf.coversTop_koszulPresentation`: the opens carrying a
  Koszul presentation of a Koszul-regular sheaf of ideals cover `Y`.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isExteriorAlgebra_genOver_descend_presentation`: over
  such an open, the composition-product algebra is an exterior algebra on its degree-one piece.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.squareZero_id_descend_koszulRegular`: the elements of
  degree one of the algebra have square zero.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isIso_desc_app_koszulRegular`: the isomorphism.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Definition 31.21.2 (Tag 063D)](https://stacks.math.columbia.edu/tag/063D)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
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

/-! ### The cover, with its sequences carried in the index -/

/-- A Koszul presentation of a sheaf of ideals: an open `U` of `Y` together with sections
`f₁, …, f_r` of `O_Y` over `U` generating the sheaf of ideals there whose Koszul complex is
acyclic in positive degrees.  This is the local hypothesis of [Stacks, Tag 063D] part (2) with
the witnessing sequence kept. -/
structure KoszulPresentation (Y : RingedSpace.{u, u})
    (J : (structureSheafModule Y).Submodule) where
  /-- The open of `Y` over which the presentation lives. -/
  U : Opens Y.carrier
  /-- The length of the generating sequence. -/
  r : ℕ
  /-- The generating sequence of sections of `O_Y` over `U`. -/
  f : Fin r → Y.presheaf.obj (op U)
  /-- The Koszul complex of the sequence is acyclic in positive degrees. -/
  koszulExact : IsKoszulSequenceExactOn Y U f (fun j ↦ 0 < j)
  /-- The sequence generates the sheaf of ideals over `U`. -/
  generated : IsGeneratedByOn Y J U f

section Cover

variable {Y : RingedSpace.{u, u}} (J : (structureSheafModule Y).Submodule)

/-- The opens carrying a Koszul presentation of a Koszul-regular sheaf of ideals exhaust
`Y`. Every point lies in one of them, by
`exists_koszulPresentation_of_isKoszulRegularIdealSheaf`, whose witnessing sequence is the one the
index records. -/
theorem iSup_koszulPresentation_eq_top (hJ : IsKoszulRegularIdealSheaf Y J) :
    (⨆ d : KoszulPresentation Y J, d.U) = ⊤ := by
  refine SetLike.ext fun x ↦ ⟨fun _ ↦ Opens.mem_top x, fun _ ↦ ?_⟩
  obtain ⟨U, hxU, r, f, hkos, hgen⟩ :=
    exists_koszulPresentation_of_isKoszulRegularIdealSheaf J hJ x
  exact Opens.mem_iSup.mpr ⟨⟨U, r, f, hkos, hgen⟩, hxU⟩

/-- A Koszul-regular sheaf of ideals admits a Koszul presentation on a cover of all of `Y`,
indexed by the presentations themselves.  The gluing of [Stacks, Tag 0BQY] uses this
covering family. -/
theorem coversTop_koszulPresentation (hJ : IsKoszulRegularIdealSheaf Y J) :
    (Opens.grothendieckTopology Y.carrier).CoversTop
      (fun d : KoszulPresentation Y J ↦ d.U) :=
  (Opens.coversTop_iff _ _).mpr (IsOpenCover.mk (iSup_koszulPresentation_eq_top J hJ))

end Cover

/-! ### The gluing -/

section Glue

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
  {F : _root_.SheafOfModules.{u} (structureSheafRing Y)}
  (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing Y))
  (Q : CochainComplex (_root_.SheafOfModules.{u}
    (structureSheafRing Y)) ℤ) (hQ : Q.IsKInjective)
  (e : DerivedCategory.Q.obj
      ((single (_root_.SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ) 0).obj (cokernel Φ)) ≅
    DerivedCategory.Q.obj Q)
  {Osharp : Sheaf (Opens.grothendieckTopology Y.carrier) CommRingCat.{u}}
  (α : structureSheafRing Y ⟶
    toRingCat (Opens.grothendieckTopology Y.carrier) Osharp)
  [hαloc : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y.carrier) α.hom]
  (hAglob : ∀ (n : ℤ) (W : (Opens Y.carrier)ᵒᵖ)
      (b : (structureSheafRing Y).obj.obj W),
    b ∈ RingHom.ker (α.hom.app W).hom →
      ∀ m : ((globalHomologyGradedAlgebra Q).piece n).val.obj W, b • m = 0)
  (hgen : ∀ d : KoszulPresentation Y J, ∀ W : (Over d.U)ᵒᵖ,
    sectionIdeal (sliceIdealOfSections d.U d.f) W =
      sectionIdeal (idealOfHom (O := Y.sheaf.over d.U)
        ((_root_.SheafOfModules.overFunctor.{u}
          (structureSheafRing Y) d.U).map Φ)) W)
  (θ : ∀ d : KoszulPresentation Y J,
    DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u}
        (quotientRingSheaf.{u, u, u} (sliceIdealOfSections d.U d.f)) ⟶
      (toRingCat (Opens.grothendieckTopology Y.carrier) Osharp).over d.U)
  (hθloc : ∀ d : KoszulPresentation Y J,
    Presheaf.IsLocallySurjective ((Opens.grothendieckTopology Y.carrier).over d.U) (θ d).hom)
  (hθ : ∀ d : KoszulPresentation Y J,
    quotientRingHom (sliceIdealOfSections d.U d.f) ≫ θ d = overRingHom α d.U)

/-- The composition-product algebra of a K-injective resolution of the quotient, descended
along the quotient map.  The sheaf of graded algebras on `Y` whose degree-`n` piece is
`Extⁿ(O_X, O_X)` and whose multiplication is composition, read as an algebra over `O_X` rather
than over `O_Y`. -/
abbrev descendedSelfExtAlgebra : _root_.SheafOfModules.GradedAlgebra.{u, u}
    (toRingCat (Opens.grothendieckTopology Y.carrier) Osharp) :=
  descend α (globalHomologyGradedAlgebra Q) hAglob

include hgen hQ e hθloc hθ in
/-- Over the open of a
Koszul presentation the restriction of the descended composition-product algebra of the
resolution is the exterior algebra of its own degree-one piece. -/
theorem isExteriorAlgebra_genOver_descend_presentation (d : KoszulPresentation Y J) :
    _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra
      ((descendedSelfExtAlgebra Q α hAglob).over d.U)
      (genOver (𝟙 ((descendedSelfExtAlgebra Q α hAglob).piece 1)) d.U) :=
  have := hθloc d
  have : QuasiIso (koszulChainData (koszulHomOfSections (openSubspace d.U).sheaf
      fun j ↦ sectionOnRestriction Y d.U (d.f j))).augmentation :=
    quasiIso_koszulChainData_augmentation _
      (quasiIso_koszulAugmentation_restrict Y d.U d.f d.koszulExact)
  isExteriorAlgebra_genOver_descend_koszul d.U d.f
    (koszulChainData (koszulHomOfSections (openSubspace d.U).sheaf
      fun j ↦ sectionOnRestriction Y d.U (d.f j)))
    Φ (hgen d) Q hQ e α hAglob (θ d) (hθ d)

include hgen hQ e hθloc hθ in
/-- The degree-one generator of the descended composition-product algebra has square zero on
all of `Y`.  The square-zero condition is local on the site
(`SheafOfModules.GradedAlgebra.SquareZero.of_coversTop`), and over each member of the cover it
is the first half of the universal property established there. -/
theorem squareZero_id_descend_koszulRegular (hJ : IsKoszulRegularIdealSheaf Y J) :
    _root_.SheafOfModules.GradedAlgebra.SquareZero
      (𝟙 ((descendedSelfExtAlgebra Q α hAglob).piece 1)) :=
  SquareZero.of_coversTop (coversTop_koszulPresentation J hJ) fun d ↦
    (isExteriorAlgebra_genOver_descend_presentation J Φ Q hQ e α hAglob hgen θ hθloc hθ d).1

include hgen hQ e hθloc hθ in
/-- Let `Y` be a ringed space, `𝓘 ⊆ O_Y` a Koszul-regular sheaf of ideals, `O_X = O_Y/𝓘`, `Q` a
K-injective complex of `O_Y`-modules presenting `O_X`, and `A` with the degree-one generator `ι` an
exterior algebra over `O_X` of `Ext¹(O_X, O_X)`. Then the homomorphism
`⋀ⁿ(Ext¹(O_X, O_X)) ⟶ Extⁿ(O_X, O_X)` induced by the identity of `Ext¹(O_X, O_X)` is an isomorphism
in every degree `n` ([Stacks, Tag 0BQY]). -/
theorem isIso_desc_app_koszulRegular (hJ : IsKoszulRegularIdealSheaf Y J)
    (A : _root_.SheafOfModules.GradedAlgebra.{u, u}
      (toRingCat (Opens.grothendieckTopology Y.carrier) Osharp))
    (ι : (descendedSelfExtAlgebra Q α hAglob).piece 1 ⟶ A.piece 1)
    (hA : _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra A ι) (n : ℤ) :
    IsIso ((hA.desc (descendedSelfExtAlgebra Q α hAglob)
      (𝟙 ((descendedSelfExtAlgebra Q α hAglob).piece 1))
      (squareZero_id_descend_koszulRegular J Φ Q hQ e α hAglob hgen θ hθloc hθ hJ)).app n) :=
  hA.isIso_desc_app_of_coversTop _ _ (coversTop_koszulPresentation J hJ)
    (fun d ↦ SliceExterior.isExteriorAlgebra_over d.U _ A ι hA)
    (fun d ↦
      isExteriorAlgebra_genOver_descend_presentation J Φ Q hQ e α hAglob hgen θ hθloc hθ d) n

end Glue

end DCAG.AlgebraicGeometry.RegularIdealSheaf
