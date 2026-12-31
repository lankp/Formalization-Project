/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ZariskiLocallyQuasiSeparatedVeryReasonable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoverAffineAtlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Preliminaries.Categories.PullbackCancelMono
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Zariski locally quasi-separated algebraic spaces are very reasonable

An algebraic space `X` over a scheme `S` is Zariski locally quasi-separated if it has a Zariski
cover by open subspaces that are quasi-separated over `Spec ℤ`. Such a space is very reasonable: it
has a jointly surjective family of étale morphisms `U_i ⟶ X` from schemes such that both projections
`U_i ×_X U_i ⟶ U_i` are quasi-compact.

## Main results

* `AlgebraicGeometry.Space.compactSpace_of_isQuasiSeparatedOver`: a fibre product of quasi-compact
  schemes over a quasi-separated algebraic space is quasi-compact
* `AlgebraicGeometry.Space.isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated`: a
  Zariski locally quasi-separated algebraic space is very reasonable

## References

* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03KE](https://stacks.math.columbia.edu/tag/03KE)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Spaces

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Fibre products over a quasi-separated algebraic space -/

/-- Let `X` be a presheaf on the big fppf site of the terminal scheme that is quasi-separated over
it. The fibre product of two morphisms from quasi-compact schemes to `X` is quasi-compact. -/
theorem compactSpace_of_isQuasiSeparatedOver
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hXqs : IsQuasiSeparatedOver B (⊤_ Scheme.{u}) B.contains_terminal X)
    {A W Q : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} {c : yoneda.obj A ⟶ X}
    {g : yoneda.obj W ⟶ X}
    {q₁ : Q ⟶ A} {q₂ : Q ⟶ W}
    (hsq : IsPullback (yoneda.map q₁) (yoneda.map q₂) c g)
    (hA : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A))
    (hW : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W)) :
    CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj Q) := by
  have _ : HasBinaryProducts (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  have hdiag := isPullback_diag_prodMap hsq
  set i := prodComparison
    (yoneda : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal ⥤ _) A W with hi
  have _ : IsIso i := by rw [hi]; infer_instance
  have hlift : yoneda.map (prod.lift q₁ q₂) ≫ i =
      prod.lift (yoneda.map q₁) (yoneda.map q₂) := by
    refine prod.hom_ext ?_ ?_ <;> simp [hi, ← Functor.map_comp]
  have hfinal : IsPullback (yoneda.map q₁ ≫ c) (yoneda.map (prod.lift q₁ q₂)) (diag X)
      (i ≫ prod.map c g) := CategoryTheory.IsPullback.of_snd_comp_isIso (by rw [hlift]; exact hdiag)
  have hqc := hXqs.property _ _ _ hfinal
  have hprod : CompactSpace
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj (A ⨯ W)) :=
    compactSpace_of_isPullback_hom B
      (CategoryTheory.Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd)
        (prodIsProd _ _)) hA hW
  exact @QuasiCompact.compactSpace_of_compactSpace _ _
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (prod.lift q₁ q₂)) hqc hprod

/-! ### Morphisms from schemes over the terminal scheme -/

/-- The morphism from `S` to the terminal scheme in the big fppf site. -/
private noncomputable abbrev integersHom : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩

/-- A morphism `h_A ⟶ X` over `S`, as a morphism over the terminal scheme. -/
private noncomputable abbrev viewChartOverIntegers
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A : BigFppfOver B S hS} (c : yoneda.obj A ⟶ X) :
    yoneda.obj ((Over.map (integersHom B S hS)).obj A) ⟶ viewOverIntegers B S hS X :=
  ((OverShriek.relocalizeYonedaIso (integersHom B S hS)).app A).inv ≫
    (OverShriek.relocalizePresheafFunctor (integersHom B S hS)).map c

/-- The passage to the terminal scheme is compatible with the composition with a morphism of
schemes. -/
private theorem viewChartOverIntegers_yoneda_map_comp
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A A' : BigFppfOver B S hS} (m : A' ⟶ A)
    (c : yoneda.obj A ⟶ X) :
    viewChartOverIntegers B S hS (yoneda.map m ≫ c) =
      yoneda.map ((Over.map (integersHom B S hS)).map m) ≫
        viewChartOverIntegers B S hS c := by
  have hnat := (OverShriek.relocalizeYonedaIso (integersHom B S hS)).inv.naturality m
  simp only [viewChartOverIntegers, Functor.map_comp, ← Category.assoc]
  exact congrArg
    (fun z ↦ z ≫ (OverShriek.relocalizePresheafFunctor (integersHom B S hS)).map c)
    hnat.symm

/-- The passage to the terminal scheme preserves cartesian squares. -/
private theorem isPullback_viewChartOverIntegers
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A W Q : BigFppfOver B S hS}
    {c : yoneda.obj A ⟶ X} {g : yoneda.obj W ⟶ X} {q₁ : Q ⟶ A} {q₂ : Q ⟶ W}
    (hsq : IsPullback (yoneda.map q₁) (yoneda.map q₂) c g) :
    IsPullback (yoneda.map ((Over.map (integersHom B S hS)).map q₁))
      (yoneda.map ((Over.map (integersHom B S hS)).map q₂))
      (viewChartOverIntegers B S hS c) (viewChartOverIntegers B S hS g) := by
  set hiso := OverShriek.relocalizeYonedaIso (integersHom B S hS) with hisodef
  refine (hsq.map (OverShriek.relocalizePresheafFunctor (integersHom B S hS))).of_iso
    (hiso.app Q) (hiso.app A) (hiso.app W) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact hiso.hom.naturality q₁
  · exact hiso.hom.naturality q₂
  · simp [viewChartOverIntegers, hisodef]
  · simp [viewChartOverIntegers, hisodef]

/-! ### Morphisms to a quasi-separated open subspace -/

/-- Let `c : h_A ⟶ X` be a morphism from an affine scheme that factors, over the terminal scheme,
through a quasi-separated subspace. Then both projections of `A ×_X A` are quasi-compact. -/
private theorem isQuasiCompact_pullback_fst_snd_of_factorsThrough
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {A : BigFppfOver B S hS} (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A))
    (c : yoneda.obj A ⟶ X) (Y : Subfunctor (viewOverIntegers B S hS X))
    (hYqs : IsQuasiSeparatedOver B (⊤_ Scheme.{u}) B.contains_terminal Y.toFunctor)
    (hfac : ∃ ξ : yoneda.obj ((Over.map (integersHom B S hS)).obj A) ⟶ Y.toFunctor,
      ξ ≫ Y.ι = viewChartOverIntegers B S hS c) :
    IsQuasiCompact B S hS (pullback.fst c c) ∧ IsQuasiCompact B S hS (pullback.snd c c) := by
  have _ : HasBinaryProducts (BigFppfOver B S hS) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  obtain ⟨ξ, hξ⟩ := hfac
  have hrep : yoneda.relativelyRepresentable c := hX.diagonal_representable.of_diag c
  have hsq : IsPullback (yoneda.map (hrep.fst' c)) (yoneda.map (hrep.snd c)) c c :=
    hrep.isPullback' c
  have hsqZ := isPullback_viewChartOverIntegers B S hS hsq
  rw [← hξ] at hsqZ
  have hsqY : IsPullback (yoneda.map ((Over.map (integersHom B S hS)).map (hrep.fst' c)))
      (yoneda.map ((Over.map (integersHom B S hS)).map (hrep.snd c))) ξ ξ :=
    isPullback_of_comp_mono Y.ι hsqZ
  have hAc : CompactSpace ((BigFppfOver.toScheme B S hS).obj A) := inferInstance
  have hQc : CompactSpace ((BigFppfOver.toScheme B S hS).obj (hrep.pullback c)) :=
    compactSpace_of_isQuasiSeparatedOver B hYqs hsqY hAc hAc
  have hqc : ∀ q : hrep.pullback c ⟶ A, IsQuasiCompact B S hS (yoneda.map q) := fun q ↦
    isQuasiCompact_of_presheaf_quasiCompact B S hS
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2
        (quasiCompact_of_compactSpace_of_isAffine _ hA hQc))
  exact ⟨isQuasiCompact_of_domainIso B S hS hsq.isoPullback hsq.isoPullback_hom_fst (hqc _),
    isQuasiCompact_of_domainIso B S hS hsq.isoPullback hsq.isoPullback_hom_snd (hqc _)⟩

private theorem exists_affineOpen_factorsThrough_of_isZariskiCover_aux {B : BigFppfSite}
    {S : Scheme} (hS : B.Contains S) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Jz : Type u}
    {Y : Jz → Subfunctor (viewOverIntegers B S hS X)}
    (hYcov : IsZariskiCover B (⊤_ Scheme) (BigFppfSite.contains_terminal B) Jz Y)
    {A : BigFppfOver B S hS} {c : yoneda.obj A ⟶ X} {y : (BigFppfOver.toScheme B S hS).obj A}
    (hLX : IsAlgebraicSpace B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
      (viewOverIntegers B S hS X))
    {V : Jz →
      Set
        ↥((BigFppfOver.toScheme B (⊤_ Scheme) (BigFppfSite.contains_terminal B)).obj
            ((Over.map (integersHom B S hS)).obj A))} (hVopen : ∀ (j : Jz), IsOpen (V j))
    (hVmem : ∀ (j : Jz)
      (p :
        FieldValuedPoint B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
          (yoneda.obj ((Over.map (integersHom B S hS)).obj A))),
      FieldValuedPoint.class B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
            (yoneda.obj ((Over.map (integersHom B S hS)).obj A)) p ∈
          pointsMap B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
              (yoneda.obj ((Over.map (integersHom B S hS)).obj A))
              (viewChartOverIntegers B S hS c) ⁻¹'
            Set.range
              (pointsMap B (⊤_ Scheme) (BigFppfSite.contains_terminal B) (Y j).toFunctor
                (Y j).ι) ↔
        schemePoint B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
            ((Over.map (integersHom B S hS)).obj A) p ∈
          V j) {p : FieldValuedPoint B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
      (yoneda.obj ((Over.map (integersHom B S hS)).obj A))}
    (hp : schemePoint B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
        ((Over.map (integersHom B S hS)).obj A) p =
      y) {j : Jz} (hj : pointsMap B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
        (yoneda.obj ((Over.map (integersHom B S hS)).obj A)) (viewChartOverIntegers B S hS c)
        (FieldValuedPoint.class B (⊤_ Scheme) (BigFppfSite.contains_terminal B)
          (yoneda.obj ((Over.map (integersHom B S hS)).obj A)) p) ∈
      Set.range
        (pointsMap B (⊤_ Scheme) (BigFppfSite.contains_terminal B) (Y j).toFunctor (Y j).ι)) :
    ∃ (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) (j : Jz),
      IsAffineOpen O ∧
        y ∈ O ∧
          ∃ (ξ :
            yoneda.obj ((Over.map (integersHom B S hS)).obj (openSiteObject B S hS A O)) ⟶
              (Y j).toFunctor),
            ξ ≫ (Y j).ι =
              viewChartOverIntegers B S hS (yoneda.map (openSiteObjectHom B S hS A O) ≫ c) := by
  classical
  have hyV : y ∈ V j := hp ▸ (hVmem j p).1 hj
  obtain ⟨O, hOaff, hyO, hOsub⟩ :=
    _root_.AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (X := (BigFppfOver.toScheme B S hS).obj A) (x := y) (U := ⟨V j, hVopen j⟩) hyV
  refine ⟨O, j, hOaff, hyO, ?_⟩
  refine (factorsThrough_openSubspace_iff_points B (⊤_ Scheme.{u}) B.contains_terminal hLX
    (isAlgebraicSpace_yoneda B (⊤_ Scheme.{u}) B.contains_terminal _) (Y j) (hYcov.1 j) _).2 ?_
  rw [viewChartOverIntegers_yoneda_map_comp, pointsMap_comp]
  rintro z ⟨w, rfl⟩
  obtain ⟨q, rfl⟩ := Quot.exists_rep w
  refine (hVmem j (FieldValuedPoint.map B (⊤_ Scheme.{u}) B.contains_terminal _
    (yoneda.map ((Over.map (integersHom B S hS)).map (openSiteObjectHom B S hS A O))) q)).2 ?_
  rw [schemePoint_map_yoneda]
  exact hOsub (schemePoint B (⊤_ Scheme.{u}) B.contains_terminal
    ((Over.map (integersHom B S hS)).obj (openSiteObject B S hS A O)) q).2

/-- Let `c : h_A ⟶ X` be a morphism from a scheme and `Y_j` a Zariski cover of `X` over the terminal
scheme. Every point of `A` has an affine open neighbourhood whose morphism to `X` factors through
some `Y_j`. -/
private theorem exists_affineOpen_factorsThrough_of_isZariskiCover
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {Jz : Type u} (Y : Jz → Subfunctor (viewOverIntegers B S hS X))
    (hYcov : IsZariskiCover B (⊤_ Scheme.{u}) B.contains_terminal Jz Y)
    (A : BigFppfOver B S hS) (c : yoneda.obj A ⟶ X)
    (y : (BigFppfOver.toScheme B S hS).obj A) :
    ∃ (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) (j : Jz),
      IsAffineOpen O ∧ y ∈ O ∧
        ∃ ξ : yoneda.obj ((Over.map (integersHom B S hS)).obj (openSiteObject B S hS A O)) ⟶
            (Y j).toFunctor,
          ξ ≫ (Y j).ι = viewChartOverIntegers B S hS
            (yoneda.map (openSiteObjectHom B S hS A O) ≫ c) := by
  classical
  have hLX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS X) :=
    isAlgebraicSpace_relocalize B (B.obj hS) (B.obj B.contains_terminal) (integersHom B S hS) X hX
  have hYpoints := (isZariskiCover_iff_iUnion_points B (⊤_ Scheme.{u}) B.contains_terminal
    (viewOverIntegers B S hS X) hLX Jz Y hYcov.1).1 hYcov
  choose V hVopen hVmem using fun j : Jz ↦
    (isOpen_pointTopology_iff B (⊤_ Scheme.{u}) B.contains_terminal
      (Set.range (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal (Y j).toFunctor (Y j).ι))).1
      (isOpen_range_pointsMap_of_isOpenImmersion B (⊤_ Scheme.{u}) B.contains_terminal _
        (hYcov.1 j).2)
      ((Over.map (integersHom B S hS)).obj A) (viewChartOverIntegers B S hS c)
  obtain ⟨p, hp⟩ := exists_fieldValuedPoint_schemePoint_eq B (⊤_ Scheme.{u}) B.contains_terminal
    ((Over.map (integersHom B S hS)).obj A) y
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1
    (hYpoints.ge (Set.mem_univ (pointsMap B (⊤_ Scheme.{u}) B.contains_terminal _
    (viewChartOverIntegers B S hS c) (p.class B (⊤_ Scheme.{u}) B.contains_terminal _))))
  exact exists_affineOpen_factorsThrough_of_isZariskiCover_aux hS hYcov hLX hVopen hVmem hp
      hj

/-! ### Zariski locally quasi-separated spaces are very reasonable -/

/-- A Zariski locally quasi-separated algebraic space is very reasonable: `(ζ) ⇒ (ε)` in [Stacks,
Tag 03JX]. -/
@[stacks 03JX "(zeta) implies (epsilon)"]
theorem isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hζ : IsAbsolutelyZariskiLocallyQuasiSeparated B S hS X) :
    IsVeryReasonableSpace B S hS X := by
  obtain ⟨Jz, Y, hYcov, hYqs⟩ := hζ
  obtain ⟨Ai, Xa, hXacov, hatlas⟩ := exists_zariski_cover_affine_etale_atlas B S hS X hX
  refine isVeryReasonableSpace_of_isZariskiCover B S hS X Ai Xa hXacov fun a ↦ ?_
  obtain ⟨Ua, fa, -, hUaAff, hfaSurj, hfaEt, -, -⟩ := hatlas a
  choose O j hO hyO hfac using
    exists_affineOpen_factorsThrough_of_isZariskiCover B S hS hX Y hYcov Ua
      (fa ≫ (Xa a).ι)
  refine ⟨(BigFppfOver.toScheme B S hS).obj Ua, fun y ↦ openSiteObject B S hS Ua (O y),
    fun y ↦ yoneda.map (openSiteObjectHom B S hS Ua (O y)) ≫ fa,
    isLocallySurjective_sigmaDesc_yoneda_map_comp B S hS _ _
      (fun y ↦ inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion (O y).ι))
      (fun y ↦ ⟨y, (⟨y, hyO y⟩ : (O y).toScheme), rfl⟩)
      (isLocallySurjective_of_surjective_etale B S hS fa hfaSurj hfaEt), fun y ↦ ⟨?_, ?_⟩⟩
  · exact isEtale_of_presheaf_etale B S hS
      (etale_comp_of_scheme B S hS (openSiteObjectHom B S hS Ua (O y)) fa
        (inferInstanceAs (_root_.AlgebraicGeometry.Etale (O y).ι)) hfaEt)
  · exact (isQuasiCompact_pullback_comp_mono_iff B S hS _ (Xa a).ι).1
      (isQuasiCompact_pullback_fst_snd_of_factorsThrough B S hS hX
        (A := openSiteObject B S hS Ua (O y)) (hO y) _ (Y (j y))
        (hYqs (j y)) (by simpa only [Category.assoc] using hfac y))

end AlgebraicGeometry.Space

end
