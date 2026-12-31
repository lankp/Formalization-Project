/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/NoetherianReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedFinitePresentationEmbedding
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AbsoluteNoetherianApproximation.Main
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChangeOfBigSite.SeparatedDescent
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.NoetherianCase
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.BaseChange

/-!
# Compactifications over `Spec ℤ`

## Main results

* `AlgebraicGeometry.Space.hasCompactification_of_isSeparated_of_isFiniteType_specInt`: a separated
  morphism of finite type to a quasi-compact and quasi-separated algebraic space has a
  compactification, over the base scheme `Spec ℤ`

## References

* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
* [Stacks Project, Tag 0851](https://stacks.math.columbia.edu/tag/0851)
* [Stacks Project, Tag 0873](https://stacks.math.columbia.edu/tag/0873)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
  {D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `lim D` be a directed limit of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms.  A morphism of finite presentation to `lim D` is the base change of one
to a stage. -/
private theorem exists_isPullback_limit_π
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom B S hS (D.map a))
    (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
    (hconv : SiteContainsBaseChangeLimits B S hS D) (hL : IsAlgebraicSpace B S hS (limit D))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ limit D}
    (hf : IsFinitePresentation B S hS f) :
    ∃ (j : Iᵒᵖ) (P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (m : P ⟶ D.obj j) (q : X ⟶ P),
      IsAlgebraicSpace B S hS P ∧ IsFinitePresentation B S hS m ∧
        IsPullback q f m (limit.π D j) := by
  obtain ⟨j, P, hP, hPfp, ⟨φ⟩⟩ :=
    exists_model_of_finitePresentation_of_siteContainsBaseChangeLimits B S hS D hD hAffine
      hQc hQs
      hconv hL (Over.mk f) hX hf
  have hφ : φ.hom.left ≫ pullback.snd P.hom (limit.π D j) = f := Over.w φ.hom
  have : IsIso φ.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso φ).hom)
  refine ⟨j, P.left, P.hom, φ.hom.left ≫ pullback.fst P.hom (limit.π D j), hP, hPfp, ?_⟩
  simpa only [Category.id_comp] using IsPullback.paste_horiz
    (IsPullback.of_horiz_isIso (fst := φ.hom.left) (snd := f)
      (f := pullback.snd P.hom (limit.π D j)) (g := 𝟙 (limit D)) ⟨by rw [hφ, Category.comp_id]⟩)
    (IsPullback.of_hasPullback P.hom (limit.π D j))

/-- Let `lim D` be a directed limit of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms, and `m : P ⟶ D j` a morphism of finite presentation.  If its base
change to `lim D` is separated, then so is its base change to a later stage. -/
private theorem exists_isSeparated_pullback_fst
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom B S hS (D.map a))
    (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
    (hconv : SiteContainsBaseChangeLimits B S hS D) {j : Iᵒᵖ}
    {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hP : IsAlgebraicSpace B S hS P) {m : P ⟶ D.obj j}
    (hm : IsFinitePresentation B S hS m) {f : X ⟶ limit D} {q : X ⟶ P}
    (hq : IsPullback q f m (limit.π D j)) (hf : IsSeparated B S hS f) :
    ∃ (i : Iᵒᵖ) (b : i ⟶ j), IsSeparated B S hS (pullback.fst (D.map b) m) := by
  have hfst : IsSeparated B S hS (pullback.fst (limit.π D j) m) := by
    rw [← hq.flip.isoPullback_inv_fst]
    exact isSeparated_comp B S hS _ _ (isSeparated_of_isIso B S hS _) hf
  have hlim : IsSeparated B S hS (pullback.map (limit.π D (op (unop j))) m
      (limit.π D (op (unop j))) (𝟙 _) (𝟙 _) m (𝟙 _) (by simp) (by simp)) := by
    refine isSeparated_of_comp B S hS _ (pullback.fst (limit.π D j) (𝟙 (D.obj j))) ?_
    rw [pullback.lift_fst, Category.comp_id]
    exact hfst
  obtain ⟨i, hi, hsep⟩ :=
    exists_isSeparated_pullbackMap_of_siteContainsBaseChangeLimits B S hS D hD hAffine hconv hQc
      (unop j) m (𝟙 _) m (Category.comp_id _) hP (hD j) (hQs j)
      (isQuasiCompactSpace_source_of_isQuasiCompact B S hS (hD j) (hQc j) hm.2.1)
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hP (hQs j) hm.2.2) (hQc j) (hQs j)
      hlim
  refine ⟨op i, (homOfLE hi).op, ?_⟩
  have : IsIso (pullback.fst (D.map (homOfLE hi).op) (𝟙 (D.obj j))) :=
    pullback_fst_iso_of_right_iso _ _
  have h := isSeparated_comp B S hS _ _ hsep (isSeparated_of_isIso B S hS
    (pullback.fst (D.map (homOfLE hi).op) (𝟙 (D.obj j))))
  rwa [pullback.lift_fst, Category.comp_id] at h

/-- Let `lim D` be a directed limit of quasi-compact and quasi-separated algebraic spaces of finite
type over `Spec ℤ` with affine transition morphisms.  A separated morphism of finite presentation to
`lim D` has a compactification. -/
private theorem hasCompactification_of_isFinitePresentation_limit
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom B S hS (D.map a))
    (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
    (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
    (hft : ∀ i, IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS (D.obj i))))
    (hconv : SiteContainsBaseChangeLimits B S hS D) (hL : IsAlgebraicSpace B S hS (limit D))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ limit D}
    (hsep : IsSeparated B S hS f) (hfp : IsFinitePresentation B S hS f) :
    HasCompactification B S hS f := by
  obtain ⟨j, P, m, q, hP, hm, hq⟩ := exists_isPullback_limit_π hD hAffine hQc hQs hconv hL hX hfp
  obtain ⟨i, b, hg⟩ :=
    exists_isSeparated_pullback_fst hD hAffine hQc hQs hconv hP hm hq hsep
  have hPi : IsAlgebraicSpace B S hS (pullback (D.map b) m) :=
    isAlgebraicSpace_pullback B S hS _ _ (hD i) hP (hD j)
  have hgft : IsFiniteType B S hS (pullback.fst (D.map b) m) :=
    isFiniteType_of_isFinitePresentation B S hS (isFinitePresentation_of_isPullback B S hS hPi hP
      (hD i) (hD j) (IsPullback.of_hasPullback (D.map b) m).flip hm)
  rw [← limit.w D b] at hq
  refine HasCompactification.of_isPullback
    (q := pullback.lift (f ≫ limit.π D i) q (by rw [Category.assoc]; exact hq.w.symm))
    (IsPullback.of_right (by rwa [pullback.lift_snd]) (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (D.map b) m).flip) (hD i) hL ?_
  exact hasCompactification_of_isFiniteType_viewOverIntegers hPi (hD i) (hQc i) (hQs i) (hft i) _
    hg hgft

/-- Let `Y` be a quasi-compact and quasi-separated algebraic space over `Spec ℤ`, and `f : X ⟶ Y` a
separated morphism of finite type.  Then `f` has a compactification. -/
theorem hasCompactification_of_isSeparated_of_isFiniteType_specInt
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hY : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal Y)
    (hYqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal Y)
    (hYqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal Y)
    (hsep : IsSeparated B (⊤_ Scheme.{u}) B.contains_terminal f)
    (hft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal f) :
    HasCompactification B (⊤_ Scheme.{u}) B.contains_terminal f := by
  obtain ⟨X', i, f', hX', hi, hf'sep, hf'fp, rfl⟩ :=
    exists_isClosedImmersion_isSeparated_isFinitePresentation_of_isFiniteType B _
      B.contains_terminal hX hY f hft
      hsep hYqc hYqs
  refine HasCompactification.of_isClosedImmersion i hX' hY hi ?_
  obtain ⟨U, a, -, has, hae⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B (⊤_ Scheme.{u})
      B.contains_terminal Y hY).mp
      hYqc
  obtain ⟨A, hconv⟩ := hasConventionalNoetherianApproximation_of_etaleAtlas hY hYqc hYqs U a has
    hae
  let := A.preorder
  let := A.nonempty
  let := A.isDirected
  have hQc : ∀ j, IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal (A.diagram.obj j) :=
    fun j ↦
    isQuasiCompactSpace_of_isFiniteType_viewOverIntegers (A.isFiniteTypeOverIntegers j)
  have hL : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (limit A.diagram) :=
    isAlgebraicSpace_limit_of_siteContainsBaseChangeLimits B
      (⊤_ Scheme.{u}) B.contains_terminal A.diagram hconv
      A.isAlgebraicSpace A.isAffineHom_map hQc
  let e : Y ≅ limit A.diagram := A.isLimit.conePointUniqueUpToIso (limit.isLimit A.diagram)
  refine HasCompactification.of_isPullback (q := 𝟙 X') (f := f' ≫ e.hom) (g := e.hom)
    (IsPullback.of_horiz_isIso ⟨by simp⟩) hL hY ?_
  refine hasCompactification_of_isFinitePresentation_limit A.isAlgebraicSpace
    A.isAffineHom_map hQc A.isAbsolutelyQuasiSeparated A.isFiniteTypeOverIntegers hconv hL hX'
    (isSeparated_comp B _ B.contains_terminal _ _ hf'sep
      (isSeparated_of_isIso B _ B.contains_terminal _)) ?_
  exact isFinitePresentation_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal hX' hX' hL hY
    (IsPullback.of_horiz_isIso (fst := 𝟙 X') (snd := f' ≫ e.hom) (f := f') (g := e.inv)
      ⟨by simp⟩) hf'fp

end AlgebraicGeometry.Space
