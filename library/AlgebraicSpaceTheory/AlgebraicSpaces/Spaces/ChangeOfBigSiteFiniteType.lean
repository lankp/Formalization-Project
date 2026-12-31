/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEssentialImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteTypeOverIntegers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientKernelPair
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientLimit
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquarePushout

/-!
# Algebraic spaces of finite type over the integers and larger big fppf sites

A quasi-separated algebraic space of finite type over `Spec ℤ` has a surjective étale chart
by an affine scheme of finite type with quasi-compact kernel pair.  Both schemes have size at most
that of `Spec ℤ`, so the space comes from every big fppf site contained in the given one.

## Main results

* `AlgebraicGeometry.mem_essImage_changeBigSite_of_isFiniteType`: such a space is in the essential
  image of `changeBigSite`.
* `AlgebraicGeometry.isAbsolutelyQuasiSeparated_and_isFiniteType_of_changeBigSite`: the inverse
  image reflects quasi-separated algebraic spaces of finite type over `Spec ℤ`.

## References

* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
* [Stacks Project, Tag 07S4](https://stacks.math.columbia.edu/tag/07S4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u})

/-- If a presheaf `X` is of finite type over `Spec ℤ` and `h_V ⟶ X` is étale, then the scheme `V` is
locally of finite type over `Spec ℤ`. -/
theorem locallyOfFiniteType_terminal_from_of_etale
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from X))
    {V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} {q : yoneda.obj V ⟶ X}
    (hqe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf q) :
    LocallyOfFiniteType (terminal.from
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)) := by
  let T := BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal
  let I : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
    Over.mk (𝟙 (B.obj B.contains_terminal))
  have hid (U) : (MorphismProperty.inverseImage @Etale.{u} T) (𝟙 U) := by
    have : IsIso (T.map (𝟙 U)) := inferInstance
    exact (inferInstance : Etale (T.map (𝟙 U)))
  have hI : IsTerminal (yoneda.obj I) :=
    (Over.mkIdTerminal (X := B.obj B.contains_terminal)).isTerminalObj yoneda _
  have hlft : LocallyOfFiniteType (T.map (Over.mkIdTerminal.from V : V ⟶ I)) :=
    hft.1 V I q (hI.uniqueUpToIso terminalIsTerminal).hom _ hqe
      (presheaf_of_isIso B _ B.contains_terminal (MorphismProperty.RespectsIso.inverseImage _ _) hid
        _)
      (terminal.hom_ext _ _)
  have he : terminal.from (T.obj V) = T.map (Over.mkIdTerminal.from V : V ⟶ I) :=
    terminal.hom_ext _ _
  rwa [he]

/-- A quasi-compact scheme locally of finite type over an affine scheme `T` has size at most `|T|`.
-/
private theorem size_le_of_compactSpace_of_isAffine {W T : Scheme.{u}} (f : W ⟶ T)
    (hf : LocallyOfFiniteType f) (hT : IsAffine T) (hW : CompactSpace W) : W.size ≤ T.size := by
  have := quasiCompact_of_compactSpace_of_isAffine f hT hW
  exact Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact f

/-- A quasi-separated algebraic space of finite type over `Spec ℤ` has a surjective étale chart `V`
that is affine and locally of finite type over `Spec ℤ`, with quasi-compact kernel pair `Q`, such
that `V` and `Q` have size at most that of `Spec ℤ`. -/
theorem exists_affine_etale_atlas_of_isFiniteType
    (X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal X))) :
    ∃ (V Q : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) (r s : Q ⟶ V)
      (q : yoneda.obj V ⟶ X),
      IsPullback (yoneda.map r) (yoneda.map s) q q ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf q ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf q ∧
      IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V) ∧
      CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj Q) ∧
      LocallyOfFiniteType (terminal.from
        ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)) ∧
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V).size
        ≤ (⊤_ Scheme.{u}).size ∧
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj Q).size
        ≤ (⊤_ Scheme.{u}).size := by
  have hTaff : IsAffine (⊤_ Scheme.{u}) :=
    IsAffine.of_isIso (specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal).inv
  have hft' := isFiniteType_terminal_of_isFiniteType_viewOverIntegers B hft
  obtain ⟨V, q, hV, hqsurj, hqet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B _ B.contains_terminal X hX).1
      (isQuasiCompactSpace_of_isFiniteType_terminal B hft')
  have hqe := (isEtale_iff_presheaf_of_yoneda B _ B.contains_terminal q).1 hqet
  have hR := hqe.rep.isPullback' q
  have hVc : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V) :=
    inferInstance
  have hQc := compactSpace_of_isAbsolutelyQuasiSeparated B _ B.contains_terminal hqs hR hVc hVc
  have hlft := locallyOfFiniteType_terminal_from_of_etale B hft' hqe
  have hVsize := size_le_of_compactSpace_of_isAffine
    (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)) hlft hTaff
      hVc
  have : Etale ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (hqe.rep.snd q)) :=
    hqe.property q _ _ hR
  exact ⟨V, _, _, _, q, hR, hqsurj, hqe, hV, hQc, hlft, hVsize,
    (size_le_of_compactSpace_of_isAffine
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map
      (hqe.rep.snd q)) inferInstance hV hQc).trans hVsize⟩

/-- If an algebraic space over `Spec ℤ` has a surjective étale chart by an affine scheme of finite
type with quasi-compact kernel pair, then it is quasi-separated and of finite type over `Spec ℤ`. -/
theorem isAbsolutelyQuasiSeparated_and_isFiniteType_of_affine_etale_atlas
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    {V Q : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} {r s : Q ⟶ V} {q : yoneda.obj V ⟶ X}
    (hR : IsPullback (yoneda.map r) (yoneda.map s) q q)
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf q)
    (hV : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V))
    (hQ : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj Q))
    (hlft : LocallyOfFiniteType
      (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V))) :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X ∧
      IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
        (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal X)) := by
  have : QuasiSeparatedSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V) :=
    inferInstance
  exact ⟨isAbsolutelyQuasiSeparated_of_etaleAtlas_quasiCompact_projection B _ B.contains_terminal hX
    hqs hqe
      (@QuasiSeparated.of_quasiSeparatedSpace _ _ _ this) hR
      (quasiCompact_of_compactSpace_of_isAffine _ hV hQ),
    GluedEtaleQuotient.isFiniteType_of_chart hX q hqe hqs hlft⟩

end AlgebraicGeometry.Space

namespace AlgebraicGeometry

open Space

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B')


/-- A quasi-separated algebraic space of finite type over `Spec ℤ` on the larger site is the inverse
image of an algebraic space on the smaller site that has a surjective étale chart by an affine
scheme of finite type with quasi-compact kernel pair. -/
theorem exists_changeBigSite_iso_of_isFiniteType
    (Z' : AlgebraicSpaces B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal))
    (hqs : IsAbsolutelyQuasiSeparated B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
      Z'.obj)
    (hft : IsFiniteType B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
      (terminal.from (viewOverIntegers B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
        Z'.obj))) :
    ∃ (X : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal)
      (V Q : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
      (r s : Q ⟶ V) (q : yoneda.obj V ⟶ X.obj),
      IsPullback (yoneda.map r) (yoneda.map s) q q ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf q ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf q ∧
      IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V) ∧
      CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj Q) ∧
      LocallyOfFiniteType (terminal.from
        ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)) ∧
      Nonempty ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).obj X ≅ Z') := by
  obtain ⟨V', Q', r', s', q', hR', hq's, hq'e, hV', hQ', hlft', hV'size, hQ'size⟩ :=
    exists_affine_etale_atlas_of_isFiniteType B' Z'.obj Z'.property hqs hft
  let V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
    Over.mk (Y := B.obj (hV'size.trans_lt B.contains_terminal)) (X := B.obj B.contains_terminal)
      ⟨V'.hom.hom⟩
  let Q : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
    Over.mk (Y := B.obj (hQ'size.trans_lt B.contains_terminal)) (X := B.obj B.contains_terminal)
      ⟨Q'.hom.hom⟩
  let res (a : Q' ⟶ V') : Q ⟶ V := Over.homMk ⟨a.left.hom⟩
    (ObjectProperty.hom_ext _ (congrArg (·.hom) (Over.w a)))
  obtain ⟨X, q, hR, hqs, hqe, hX⟩ :=
    exists_changeBigSite_iso_of_small_etale_atlas B B' h _ B.contains_terminal Z'
    V Q (res r') (res s') q' hR' hq's hq'e
  exact ⟨X, V, Q, res r', res s', q, hR, hqs, hqe, hV', hQ', hlft', hX⟩

/-- A quasi-separated algebraic space of finite type over `Spec ℤ` on the larger site is in the
essential image of `changeBigSite`. -/
theorem mem_essImage_changeBigSite_of_isFiniteType
    (Z' : AlgebraicSpaces B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal))
    (hqs : IsAbsolutelyQuasiSeparated B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
      Z'.obj)
    (hft : IsFiniteType B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
      (terminal.from (viewOverIntegers B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
        Z'.obj))) :
    (changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).essImage Z' := by
  obtain ⟨X, -, -, -, -, -, -, -, -, -, -, -, hX⟩ :=
    exists_changeBigSite_iso_of_isFiniteType B B' h Z' hqs hft
  exact ⟨X, hX⟩

/-- An algebraic space over `Spec ℤ` is quasi-separated and of finite type if its inverse image on a
larger big fppf site is. -/
theorem isAbsolutelyQuasiSeparated_and_isFiniteType_of_changeBigSite
    (Z : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal)
    (hqs : IsAbsolutelyQuasiSeparated B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
      ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).obj Z).obj)
    (hft : IsFiniteType B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
      (terminal.from (viewOverIntegers B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
        ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).obj Z).obj))) :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal Z.obj ∧
      IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
        (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal Z.obj)) := by
  obtain ⟨X, V, Q, r, s, q, hR, hqsurj, hqe, hV, hQ, hlft, ⟨eX⟩⟩ :=
    exists_changeBigSite_iso_of_isFiniteType B B' h _ hqs hft
  let eo : X.obj ≅ Z.obj := (ObjectProperty.ι _).mapIso
    ((changeBigSite_fullyFaithful B B' h (⊤_ Scheme.{u}) B.contains_terminal).some.preimageIso eX)
  have hR' : IsPullback (yoneda.map r) (yoneda.map s) (q ≫ eo.hom) (q ≫ eo.hom) :=
    hR.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eo (by simp) (by simp)
      ((Category.id_comp _).symm) ((Category.id_comp _).symm)
  have : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  exact isAbsolutelyQuasiSeparated_and_isFiniteType_of_affine_etale_atlas B Z.property hR'
    (MorphismProperty.RespectsIso.postcomp _ eo.hom q hqsurj)
    (MorphismProperty.RespectsIso.postcomp _ eo.hom q hqe) hV hQ hlft

end AlgebraicGeometry
