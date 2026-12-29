/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfFiniteTypeOverIntegers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionSpaceFinitePart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalChartDecomposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedHigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RelativeDual
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriek
public import TopicsForDerivedCategoriesInGeometry.Duality.FlatBoundedBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.RhoComposite
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.SigmaFiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperTimesIdentity

/-!
# The upper shriek functor of a separated étale morphism is the derived pullback

For a separated étale morphism `f : Y ⟶ X` of Noetherian algebraic spaces, `f^! ≅ Lf^*` as functors
`D_qc(X) ⥤ D_qc(Y)` ([GL26b, Lemma 3.2]).  Since `f` is flat,
`Lf^*E ⊗^L f^!𝒪_X ≅ f^!E` naturally in `E` ([GL26, Lemma 2.24]), and `f^!𝒪_X ≅ 𝒪_Y` by base change
of `f` along itself and the diagonal `Δ_f : Y ⟶ Y ×_X Y`, an open and closed immersion.

## Main definitions

* `DCAG.Duality.diagCompactification`: the compactification
  `Δ_f = 𝟙 ∘ Δ_f` of the diagonal of an étale morphism.
* `DCAG.Duality.upperShriekDiagIso`: `Δ_f^! ≅ LΔ_f^*`.
* `DCAG.Duality.upperShriekIdIso`: `𝟙^! ≅ 𝟭`.
* `DCAG.Duality.upperShriekIsoPullQcOfStructureIso`: the isomorphism
  `f^! ≅ Lf^*` given by an isomorphism `f^!𝒪_X ≅ 𝒪_Y`.

## Main results

* `DCAG.Duality.nonempty_upperShriek_structureQcObj_iso`: `f^!𝒪_X ≅ 𝒪_Y`.
* `DCAG.Duality.nonempty_upperShriek_iso_pullQc_of_isEtale`: **Lemma 3.2**
  (`lem:upper_shriek_equals_pullback_for_etale`).
* `DCAG.Duality.nonempty_upperShriek_iso_pullQc_opensInclusion`: the example
  of the inclusion `j : U ⟶ S` of an open subscheme of a Noetherian scheme, `j^! ≅ Lj^*`.

## Implementation notes

`f^!` is `upperShriek c` for a Nagata compactification `c` of `f`; the statements hold for every
compactification.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Stacks Project, Tag 05W1](https://stacks.math.columbia.edu/tag/05W1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace

namespace DCAG.Duality

open DCAG.AlgebraicSpace

open DCAG.IntegralTransform DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- The diagonal `Δ_f : Y ⟶ Y ×_X Y` of a separated morphism is a closed immersion. -/
theorem isClosedImmersion_selfFibreDiag (hsep : IsSeparated B S hS f.hom) :
    IsClosedImmersion B S hS (selfFibreDiagonal B S hS f).hom :=
  hsep

/-- `LΔ_f^*Lr₂^* ≅ L𝟙^*`, since `r₂ ∘ Δ_f = 𝟙`. -/
def pullQcSelfFibreSndCompDiagIso :
    pullQc (selfFibreSnd B S hS f) ⋙ pullQc (selfFibreDiagonal B S hS f) ≅ pullQc (𝟙 Y) :=
  quasicoherentDerivedModulePullbackCompIso (selfFibreDiagonal B S hS f) (selfFibreSnd B S hS f) ≪≫
    eqToIso (by rw [selfFibreDiagonal_comp_snd])

/-- The Nagata compactification `Y ⟶ Y ×_X Y ⟶ Y ×_X Y` of the diagonal of an étale morphism,
by the diagonal, an open immersion ([Stacks, Tag 05W1]; AxiomMath's
`isOpenImmersion_selfFibreDiagonal`), followed by the identity. -/
def diagCompactification (hét : IsEtale B S hS f.hom) :
    Compactification (selfFibreDiagonal B S hS f) where
  space := selfFibreSquare B S hS f
  j := selfFibreDiagonal B S hS f
  p := 𝟙 _
  isOpenImmersion_j := isOpenImmersion_selfFibreDiagonal B S hS f hét
  isProper_p := AlgebraicSpace.isProperHom_id _
  fac := Category.comp_id _

variable {f}

/-- `Δ_f^! ≅ LΔ_f^*` for the compactification `diagCompactification` of the diagonal of an
étale morphism: `𝟙^× ≅ 𝟭`. -/
def upperShriekDiagIso (hét : IsEtale B S hS f.hom)
    (hWN : IsNoetherian B S hS B.contains_terminal (selfFibreSquare B S hS f).1) :
    upperShriek (diagCompactification f hét) hWN.1 hWN.2.1 ≅ pullQc (selfFibreDiagonal B S hS f) :=
  Functor.isoWhiskerRight (upperTimesIdIso (selfFibreSquare B S hS f)
    ((diagCompactification f hét).isQcqsHom_p hWN.1 hWN.2.1)) _ ≪≫ Functor.leftUnitor _

/-- `𝟙^! ≅ 𝟭` on `D_qc(Y)` for the compactification of the identity by itself. -/
def upperShriekIdIso (hYN : IsNoetherian B S hS B.contains_terminal Y.1) :
    upperShriek (Compactification.ofProper (𝟙 Y) (AlgebraicSpace.isProperHom_id Y))
      hYN.1 hYN.2.1 ≅ 𝟭 _ :=
  Functor.isoWhiskerRight (upperTimesIdIso Y (isQcqsHom_of_qcqs _ hYN.1 hYN.2.1 hYN.2.1)) _ ≪≫
    Functor.leftUnitor _ ≪≫ pullQcIdIso Y

/-- For every compactification of an endomorphism of `Y` equal to the identity, its upper shriek
functor is isomorphic to the identity of `D_qc(Y)`. -/
theorem nonempty_upperShriek_iso_id {g : Y ⟶ Y} (hg : g = 𝟙 Y) (c : Compactification g)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) :
    Nonempty (upperShriek c hYN.1 hYN.2.1 ≅ 𝟭 (AlgebraicSpace.Dqc Y).FullSubcategory) := by
  subst hg
  obtain ⟨e⟩ := nonempty_upperShriek_iso c
    (Compactification.ofProper (𝟙 Y) (AlgebraicSpace.isProperHom_id Y)) hYN
    hYN.1 hYN.2.1
  exact ⟨e ≪≫ upperShriekIdIso hYN⟩

/-- An étale separated morphism of Noetherian algebraic spaces is a 1-morphism of
`(Sp/S)_{Noeth,sep,fp}`. -/
theorem isNoethSepFpHom_of_isEtale (hYN : IsNoetherian B S hS B.contains_terminal Y.1)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hsep : IsSeparated B S hS f.hom)
    (hét : IsEtale B S hS f.hom) : IsNoethSepFpHom f where
  noetherian_source := hYN
  noetherian_target := hXN
  separated := hsep
  finitePresentation := ⟨isLocallyOfFinitePresentation_of_isEtale B S hS hét,
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXN.2.1 hYN.1 f.hom,
    isQuasiSeparated_of_isSeparated B S hS hsep⟩

/-- The fibre product `Y ×_X Y` is Noetherian for `f : Y ⟶ X` separated étale between Noetherian
algebraic spaces: its projection to `Y` is separated of finite type. -/
theorem isNoetherian_selfFibre (hYN : IsNoetherian B S hS B.contains_terminal Y.1)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hsep : IsSeparated B S hS f.hom)
    (hét : IsEtale B S hS f.hom) : IsNoetherian B S hS B.contains_terminal
    (selfFibreSquare B S hS f).1 := by
  have sq := IsPullback.of_hasPullback f.hom f.hom
  have hqc : IsQuasiCompact B S hS f.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXN.2.1 hYN.1 f.hom
  exact isNoetherian_of_isFiniteType_of_isQuasiSeparated B.contains_terminal
    (selfFibreSquare B S hS f).2 Y.2
    (selfFibreFst B S hS f).hom
    ⟨isLocallyOfFiniteType_of_isEtale B S hS Y.2
      (isEtale_of_isPullback_of_isAlgebraicSpace B S hS sq (selfFibreSquare B S hS f).2 Y.2 Y.2
        X.2 hét),
      isQuasiCompact_of_isPullback B S hS sq.flip hqc⟩
    (isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isPullback_algebraicSpaces B S hS (isPullback_selfFibreSquare B S hS f).flip
        hsep)) hYN

/-- `𝒪_X` lies in `D^+_qc(X)`. -/
theorem dplusQc_structureQcObj (X : AlgebraicSpaces B S hS) :
    DplusQc X (structureQcObj X).obj :=
  ⟨⟨0, fun n hn ↦ DerivedCategory.isZero_of_isGE _ 0 n hn
    (hX := DerivedCategory.instIsGEObjSingleFunctor _ _)⟩, (structureQcObj X).property⟩

/-- `Δ_f^! ∘ r₁^! ≅ 𝟭` for the first projection `r₁ : Y ×_X Y ⟶ Y`: `r₁ ∘ Δ_f = 𝟙` is proper
([GL26, Lemma 2.21 (3)]). -/
theorem nonempty_upperShriek_selfFibreFst_comp_diag (hYN :
    IsNoetherian B S hS B.contains_terminal Y.1)
    (hWN : IsNoetherian B S hS B.contains_terminal (selfFibreSquare B S hS f).1)
    (hét : IsEtale B S hS f.hom)
    (c : Compactification (selfFibreFst B S hS f)) :
    Nonempty (upperShriek c hYN.1 hYN.2.1 ⋙
      upperShriek (diagCompactification f hét) hWN.1 hWN.2.1 ≅
        𝟭 (AlgebraicSpace.Dqc Y).FullSubcategory) := by
  let D : RhoData (selfFibreDiagonal B S hS f) (selfFibreFst B S hS f) :=
    { c₁ := diagCompactification f hét
      c₂ := c
      c₃ :=
        { space := c.space
          j := c.j
          p := 𝟙 _
          isOpenImmersion_j := c.isOpenImmersion_j
          isProper_p := AlgebraicSpace.isProperHom_id _
          fac := (Category.comp_id _).trans (Category.id_comp _).symm } }
  have hprop : IsProper B S hS (selfFibreDiagonal B S hS f ≫ selfFibreFst B S hS f).hom := by
    rw [selfFibreDiagonal_comp_fst]
    exact AlgebraicSpace.isProperHom_id Y
  have hiso (E) : IsIso ((rho D hYN hWN).app E) :=
    isIso_rho_app_of_isProper_comp D hYN hWN hprop E
  have : IsIso (rho D hYN hWN) := NatIso.isIso_of_isIso_app _
  obtain ⟨e⟩ := nonempty_upperShriek_iso_id (selfFibreDiagonal_comp_fst B S hS f) D.comp hYN
  exact ⟨(asIso (rho D hYN hWN)).symm ≪≫ e⟩

/-- **`f^!𝒪_X ≅ 𝒪_Y`** for `f : Y ⟶ X` separated étale between Noetherian algebraic spaces and
every compactification of `f`. -/
theorem nonempty_upperShriek_structureQcObj_iso (hYN : IsNoetherian B S hS B.contains_terminal Y.1)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hsep : IsSeparated B S hS f.hom)
    (hét : IsEtale B S hS f.hom) (c : Compactification f) :
    Nonempty ((upperShriek c hXN.1 hXN.2.1).obj (structureQcObj X) ≅ structureQcObj Y) := by
  have hWN := isNoetherian_selfFibre hYN hXN hsep hét
  have hfl : IsFlat B S hS f.hom := isFlat_of_isEtale B S hS hét
  let cB := compactificationBaseChange (isPullback_selfFibreSquare B S hS f).flip c
  have hbc : IsIso ((shriekBaseChange (isPullback_selfFibreSquare B S hS f).flip c hXN hYN hfl).app
      (structureQcObj X)) :=
    isIso_shriekBaseChange_app_of_isFlat (isPullback_selfFibreSquare B S hS f).flip c hXN hYN
      hfl _
      (dplusQc_structureQcObj X)
  obtain ⟨e⟩ := nonempty_upperShriek_selfFibreFst_comp_diag hYN hWN hét cB
  exact ⟨((pullQcIdIso Y).app _).symm ≪≫ ((pullQcSelfFibreSndCompDiagIso f).app _).symm ≪≫
    (pullQc (selfFibreDiagonal B S hS f)).mapIso
      (@asIso _ _ _ _ _ hbc ≪≫
        (upperShriek cB hYN.1 hYN.2.1).mapIso (BaseChange.pullStructureQcIso f)) ≪≫
    ((upperShriekDiagIso hét hWN).app _).symm ≪≫ e.app _⟩

/-- `- ⊗^L 𝒪_X ≅ 𝟭` on `D_qc(X)`. -/
def tensorQcBiFlipStructureIso (X : AlgebraicSpaces B S hS) :
    (tensorQcBi B S hS X).flip.obj (structureQcObj X) ≅ 𝟭 (AlgebraicSpace.Dqc X).FullSubcategory :=
  letI := Mates.monoidalDqc X
  MonoidalCategory.rightUnitorNatIso (AlgebraicSpace.Dqc X).FullSubcategory

/-- `Lf^*(-) ⊗^L f^!𝒪_X ≅ f^!(- ⊗^L 𝒪_X)`, naturally, for `f` flat in `(Sp/S)_{Noeth,sep,fp}`
([GL26, Lemma 2.24]). -/
def pullQcTensorUpperShriekIso (hf : IsNoethSepFpHom f) (hfl : IsFlat B S hS f.hom)
    (c : Compactification f) :
    pullQc f ⋙ (tensorQcBi B S hS Y).flip.obj
        ((upperShriek c hf.noetherian_target.1 hf.noetherian_target.2.1).obj (structureQcObj X)) ≅
      (tensorQcBi B S hS X).flip.obj (structureQcObj X) ⋙
        upperShriek c hf.noetherian_target.1 hf.noetherian_target.2.1 :=
  NatIso.ofComponents
    (fun E ↦ @asIso _ _ _ _ _ (isIso_sigma_of_hasFiniteTorDimension hf
      (HasFiniteTorDimension.of_isFlat hfl) c E (structureQcObj X)))
    (fun h ↦ by
      have := sigma_naturality c hf.noetherian_target.1 hf.noetherian_target.2.1 h
        (𝟙 (structureQcObj X))
      simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id] at this
      exact this)

/-- An isomorphism `f^!𝒪_X ≅ 𝒪_Y` gives the natural isomorphism
`f^! ≅ f^!(- ⊗^L 𝒪_X) ≅ Lf^*(-) ⊗^L f^!𝒪_X ≅ Lf^*(-) ⊗^L 𝒪_Y ≅ Lf^*`, for `f` flat in
`(Sp/S)_{Noeth,sep,fp}`. -/
def upperShriekIsoPullQcOfStructureIso (hf : IsNoethSepFpHom f) (hfl : IsFlat B S hS f.hom)
    (c : Compactification f)
    (e : (upperShriek c hf.noetherian_target.1 hf.noetherian_target.2.1).obj (structureQcObj X) ≅
      structureQcObj Y) :
    upperShriek c hf.noetherian_target.1 hf.noetherian_target.2.1 ≅ pullQc f :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (tensorQcBiFlipStructureIso X).symm _ ≪≫
    (pullQcTensorUpperShriekIso hf hfl c).symm ≪≫
    Functor.isoWhiskerLeft (pullQc f)
      ((tensorQcBi B S hS Y).flip.mapIso e ≪≫ tensorQcBiFlipStructureIso Y) ≪≫
    Functor.rightUnitor _

/-- **Lemma 3.2** (`lem:upper_shriek_equals_pullback_for_etale`): for a separated étale morphism
`f : Y ⟶ X` of Noetherian algebraic spaces, `f^! ≅ Lf^*` as functors `D_qc(X) ⥤ D_qc(Y)`, for
every Nagata compactification of `f` defining `f^!`.

Source statement: Let $f\colon Y \to X$ be a separated étale morphism of Noetherian algebraic
spaces.  Then $f^!$ is naturally isomorphic to $\mathbf{L}f^\ast$ on
$D_{\operatorname{qc}}(X)$. -/
@[paper GL26b "lem:upper_shriek_equals_pullback_for_etale"]
theorem nonempty_upperShriek_iso_pullQc_of_isEtale (hYN :
    IsNoetherian B S hS B.contains_terminal Y.1)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hsep : IsSeparated B S hS f.hom)
    (hét : IsEtale B S hS f.hom) (c : Compactification f) :
    Nonempty (upperShriek c hXN.1 hXN.2.1 ≅ pullQc f) := by
  obtain ⟨e⟩ := nonempty_upperShriek_structureQcObj_iso hYN hXN hsep hét c
  exact ⟨upperShriekIsoPullQcOfStructureIso (isNoethSepFpHom_of_isEtale hYN hXN hsep hét)
    (isFlat_of_isEtale B S hS hét) c e⟩

/-- An open subscheme `U` of the base `S`, as an algebraic space over `S`. -/
def opensSpace (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : S.Opens) :
    AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (openSubobject B S hS (Over.mk (𝟙 (B.obj hS))) U.ι inferInstance)

/-- The inclusion `U ⟶ S` of an open subscheme of the base, as a morphism of algebraic spaces
over `S` (AxiomMath's `openSubobjectHom`). -/
def opensInclusion (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : S.Opens) :
    opensSpace B S hS U ⟶ AlgebraicSpace.baseSpace B S hS :=
  ObjectProperty.homMk (yoneda.map
    (openSubobjectHom B S hS (Over.mk (𝟙 (B.obj hS))) U.ι inferInstance))

/-- The inclusion of an open subscheme of the base is an open immersion of algebraic spaces. -/
theorem isOpenImmersion_opensInclusion (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : S.Opens) : IsOpenImmersion B S hS (opensInclusion B S hS U).hom :=
  isOpenImmersion_yoneda_map_openSubobjectHom B S hS (Over.mk (𝟙 (B.obj hS))) U.ι inferInstance

/-- **Example for Lemma 3.2** (`lem:upper_shriek_equals_pullback_for_etale`): the inclusion
`j : U ⟶ S` of any open subscheme of a Noetherian scheme `S` is a separated étale morphism of
Noetherian algebraic spaces with a Nagata compactification, and `j^! ≅ Lj^*`. -/
theorem nonempty_upperShriek_iso_pullQc_opensInclusion (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) [AlgebraicGeometry.IsNoetherian S]
    (U : S.Opens) :
    ∃ (_ : IsNoetherian B S hS B.contains_terminal (opensSpace B S hS U).1)
      (hN : IsNoetherian B S hS B.contains_terminal (AlgebraicSpace.baseSpace B S hS).1)
      (c : Compactification (opensInclusion B S hS U)),
      IsSeparated B S hS (opensInclusion B S hS U).hom ∧
        IsEtale B S hS (opensInclusion B S hS U).hom ∧
        Nonempty (upperShriek c hN.1 hN.2.1 ≅ pullQc (opensInclusion B S hS U)) := by
  have : AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (Over.mk (𝟙 (B.obj hS)))) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian S)
  have hUS : AlgebraicGeometry.IsNoetherian (U : Scheme.{u}) :=
    DCAG.Duality.isNoetherian_of_isOpenImmersion U.ι
  have : AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj
      (openSubobject B S hS (Over.mk (𝟙 (B.obj hS))) U.ι inferInstance)) := by
    rw [toScheme_obj_openSubobject]
    exact hUS
  have hN : IsNoetherian B S hS B.contains_terminal (AlgebraicSpace.baseSpace B S hS).1 :=
    isNoetherian_yoneda_of_isNoetherian _
  have hUN : IsNoetherian B S hS B.contains_terminal (opensSpace B S hS U).1 :=
    isNoetherian_yoneda_of_isNoetherian _
  have hj := isOpenImmersion_opensInclusion B S hS U
  have hsep := isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS hj)
  have hét := isEtale_of_isOpenImmersion B S hS hj
  obtain ⟨c⟩ := nonempty_compactification _ hN.1 hN.2.1 hsep
    (isFiniteType_of_isNoethSepFpHom (isNoethSepFpHom_of_isEtale hUN hN hsep hét))
  exact ⟨hUN, hN, c, hsep, hét, nonempty_upperShriek_iso_pullQc_of_isEtale hUN hN hsep hét c⟩

end DCAG.Duality
