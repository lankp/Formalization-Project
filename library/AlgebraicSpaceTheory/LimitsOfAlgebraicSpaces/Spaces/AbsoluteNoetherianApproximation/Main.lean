/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AbsoluteNoetherianApproximation/Basic.lean
StacksFrontier/AlgebraicGeometry/Spaces/AbsoluteNoetherianApproximation/Main.lean
StacksFrontier/AlgebraicGeometry/Spaces/Limits/NoetherianApproximationInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; merged from the files above and
reduced to the declarations that this library needs; names, documentation, imports and proofs
revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiltrationElementarySquares
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientKernelPair
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AbsoluteNoetherianApproximation.Descend
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AbsoluteNoetherianApproximation.Extension
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Induction

/-!
# Absolute Noetherian approximation

A quasi-compact and quasi-separated algebraic space over `Spec ℤ` is the limit of a directed system
of quasi-separated algebraic spaces of finite type over `ℤ` with affine transition morphisms.

## Main definitions

* `AlgebraicGeometry.Space.HasNoetherianApproximationLE`: `X` has a Noetherian approximation over
  `Spec ℤ` with at most `κ` stages, whose inverse system satisfies
  `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.
* `AlgebraicGeometry.Space.HasConventionalNoetherianApproximation`: `X` has a Noetherian
  approximation over `Spec ℤ` whose inverse system satisfies
  `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.

## Main results

* `AlgebraicGeometry.Space.hasNoetherianApproximationLE_of_etaleAtlas`: a quasi-compact and
  quasi-separated algebraic space over `Spec ℤ` with a surjective étale atlas by an object `A` of
  the site has a Noetherian approximation whose inverse system satisfies the site convention and has
  at most `max ℵ₀ (size A)` stages.
* `AlgebraicGeometry.Space.hasSmallNoetherianApproximation_of_etaleAtlas`: a quasi-compact and
  quasi-separated algebraic space over `Spec ℤ` with a surjective étale atlas by a scheme smaller
  than the cofinality of the size cutoff has a small Noetherian approximation.
* `AlgebraicGeometry.Space.hasConventionalNoetherianApproximation_of_etaleAtlas`: a quasi-compact
  and quasi-separated algebraic space over `Spec ℤ` with a surjective étale atlas by an object of
  the site has a Noetherian approximation whose inverse system satisfies the site convention.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

/-! ### Noetherian approximations with a bounded number of stages -/

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u})

/-- `X` has a Noetherian approximation over `Spec ℤ` whose inverse system satisfies
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`. -/
def HasConventionalNoetherianApproximation
    (X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ A : NoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal X,
    letI := A.preorder; letI := A.nonempty; letI := A.isDirected
    SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal A.diagram

variable (κ : Cardinal.{u})

/-- `X` has a Noetherian approximation over `Spec ℤ` with at most `κ` stages, whose inverse system
satisfies `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`. -/
def HasNoetherianApproximationLE
    (X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ A : NoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal X,
    (letI := A.preorder; letI := A.nonempty; letI := A.isDirected
     SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal A.diagram) ∧ #A.I ≤ κ

variable {B κ}

/-- A presheaf isomorphic to one with a Noetherian approximation with at most `κ` stages has one. -/
theorem HasNoetherianApproximationLE.ofIso
    {X Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (h : HasNoetherianApproximationLE B κ X) (e : X ≅ Y) :
    HasNoetherianApproximationLE B κ Y :=
  let ⟨A, hA⟩ := h; ⟨A.ofIso e, hA⟩

/-- A Noetherian approximation with fewer stages than the cofinality of the size cutoff is small. -/
theorem HasNoetherianApproximationLE.hasSmallNoetherianApproximation
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (h : HasNoetherianApproximationLE B κ X) (hκ : κ < B.cutoff.ord.cof) :
    HasSmallNoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal X :=
  let ⟨A, _, hA⟩ := h; ⟨A, hA.trans_lt hκ⟩

/-- A quasi-separated algebraic space of finite type over `Spec ℤ` has a Noetherian approximation
with one stage. -/
theorem hasNoetherianApproximationLE_self (hκ : 1 ≤ κ)
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal X))) :
    HasNoetherianApproximationLE B κ X :=
  ⟨NoetherianApproximation.mk (I := PUnit.{u + 1})
    (diagram := (Functor.const PUnit.{u + 1}ᵒᵖ).obj X)
    (isAlgebraicSpace := fun _ ↦ hX)
    (isAffineHom_map := fun _ ↦ isAffineHom_of_isIso (𝟙 X))
    (isAbsolutelyQuasiSeparated := fun _ ↦ hqs)
    (isFiniteTypeOverIntegers := fun _ ↦ hft)
    (π := 𝟙 _) (isLimit := isLimitConstCone PUnit.{u + 1}ᵒᵖ X),
    IsSiteSmall.siteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal _
      (IsSiteSmall.of_lt_cof_op
      ((Cardinal.lt_aleph0_of_finite PUnit.{u + 1}).trans B.aleph0_lt_cutoff_cof)),
    (Cardinal.le_one_iff_subsingleton.mpr (inferInstanceAs (Subsingleton PUnit.{u + 1}))).trans hκ⟩

/-- The empty space has a Noetherian approximation with one stage. -/
theorem hasNoetherianApproximationLE_initialObj (hκ : 1 ≤ κ) :
    HasNoetherianApproximationLE B κ
      (yoneda.obj (BigFppfOver.empty B (⊤_ Scheme.{u}) B.contains_terminal)) := by
  let I := BigFppfOver.empty B (⊤_ Scheme.{u}) B.contains_terminal
  have hI : IsEmpty ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj I) :=
    inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
  have _ : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj I) :=
    inferInstance
  have hIalg := isAlgebraicSpace_yoneda B (⊤_ Scheme.{u}) B.contains_terminal I
  refine hasNoetherianApproximationLE_self hκ hIalg ?_ ?_
  · exact isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B
      (⊤_ Scheme.{u}) B.contains_terminal _
      ⟨I, inferInstance, ⟨Functor.representableByEquiv.symm (Iso.refl _)⟩⟩
  · refine GluedEtaleQuotient.isFiniteType_of_chart hIalg (𝟙 _) ?_ ?_
      (locallyOfFiniteType_terminal_from_of_isEmpty _)
    · exact GluedEtaleQuotient.presheaf_inverseImage_of_isIso _
    · exact GluedEtaleQuotient.presheaf_inverseImage_of_isIso _

end AlgebraicGeometry.Space

/-! ### The Noetherian approximation of the step -/

namespace AlgebraicGeometry.Space.GluedEtaleQuotient.System

variable {B : BigFppfSite.{u}}
  {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
  (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
  {U : Subfunctor X} {Winf Vinf : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
  (f : yoneda.obj Vinf ⟶ X)
  (h : IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) B.contains_terminal hX U f)
  (hfs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)))
      f)
  (winf : yoneda.obj Winf ⟶ U.toFunctor)
  (hwinf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf winf)
  (ιinf : Winf ⟶ Vinf)
  [AlgebraicGeometry.IsOpenImmersion
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ιinf)]
  (hWVsq : IsPullback winf (yoneda.map ιinf) U.ι f)
  {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  (D : System B Iᵒᵖ)
  (πU : (Functor.const Iᵒᵖ).obj U.toFunctor ⟶ D.base)
  (πW : (Functor.const Iᵒᵖ).obj Winf ⟶ D.chart)
  (πV : (Functor.const Iᵒᵖ).obj Vinf ⟶ D.ambient)
  (hwU : ∀ j, winf ≫ πU.app j = yoneda.map (πW.app j) ≫ D.toBase.app j)
  (hιV : ∀ j, ιinf ≫ πV.app j = πW.app j ≫ D.incl.app j)
  (hWU : ∀ j, IsPullback (yoneda.map (πW.app j)) winf (D.toBase.app j) (πU.app j))
  (hWV : ∀ j, IsPullback
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (πW.app j))
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ιinf)
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (D.incl.app j))
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (πV.app j)))
  (hVsch : IsLimit ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).mapCone
    (Cone.mk Vinf πV)))
  (hbase : ∀ j, IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.base.obj j))
  (hbaseqs : ∀ j, IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (D.base.obj j))
  (hchart : ∀ j, CompactSpace
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj (D.chart.obj j)))
  (hamb : ∀ j, CompactSpace
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj (D.ambient.obj j)))
  (hambqs : ∀ j,
    QuasiSeparatedSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
      (D.ambient.obj j)))
  (hamblft : ∀ j, LocallyOfFiniteType
    (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
      (D.ambient.obj j))))

/-- An algebraic space whose view over `Spec ℤ` is of finite type over `Spec ℤ` is quasi-compact. -/
private theorem isQuasiCompactSpace_of_isFiniteType_viewOverIntegers
    {F : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F))) :
    IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal F :=
  isQuasiCompactSpace_of_isFiniteType_terminal B
    (isFiniteType_terminal_of_isFiniteType_viewOverIntegers B h)

/-- An étale chart is relatively representable and étale. -/
private theorem presheaf_etale_of_isEtale {U : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    {F : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u} {g : yoneda.obj U ⟶ F}
    (hg : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal g) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf g :=
  (isEtale_iff_presheaf_of_yoneda B (⊤_ Scheme.{u}) B.contains_terminal g).mp hg

omit [Nonempty I] [IsDirected I (· ≤ ·)] in
include hbase hbaseqs hchart hamb hambqs in
/-- The glued étale quotients of the step are quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_quotients (j : Iᵒᵖ) :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (D.quotients.obj j) := by
  have := hamb j
  have := hambqs j
  have := hchart j
  have := compactSpace_kernelObj (D.toBase.app j) (D.etale j) (hbase j) (hbaseqs j)
  exact isAbsolutelyQuasiSeparated_quotient _ _ _ (hambqs j)
    (quasiCompact_tgt (D.toBase.app j) (D.etale j) (D.incl.app j))

omit [Nonempty I] [IsDirected I (· ≤ ·)] in
include hamb hamblft in
/-- The glued étale quotients of the step are of finite type over `Spec ℤ`. -/
theorem isFiniteType_quotients (j : Iᵒᵖ) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal
        (D.quotients.obj j))) := by
  have := hamb j
  exact isFiniteType_quotient _ _ _ (hamblft j)

include hVsch in
/-- The system of glued étale quotients satisfies the site convention. -/
theorem siteContainsBaseChangeLimits_quotients :
    SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D.quotients :=
  siteContainsBaseChangeLimits_of_chartSystem D.quotients D.ambient D.chartNat
    (fun _ ↦ qmap_surjective _ _ _) (fun _ ↦ qmap_etale _ _ _)
    (fun g ↦ (D.isPullback_chartMap g).flip) _ hVsch Vinf.left.property

include h hfs hwinf hWVsq hwU hιV hWU hWV hVsch hbase hbaseqs hchart hamb hambqs hamblft in
/-- Let `U ⊆ X` and a surjective `f : V ⟶ X` form an elementary distinguished square with `W = U ×_X
V`. Let `Wⱼ ⊆ Vⱼ`, with étale morphisms `Wⱼ ⟶ Eⱼ`, be a system indexed by `I` with `V = lim Vⱼ` and
compatible morphisms `U ⟶ Eⱼ`, for which `W` is the inverse image of `Wⱼ` both in `U` and in `V`. If
the `Vⱼ` are quasi-compact, quasi-separated and locally of finite type over `ℤ`, the `Wⱼ` are
quasi-compact and the `Eⱼ` are quasi-separated algebraic spaces, then `X` has a Noetherian
approximation indexed by `I` whose inverse system satisfies the site convention: its stages are the
glued étale quotients `D.quotients`. This is the inductive step of the absolute Noetherian
approximation ([Stacks Project, Tag 07SU]). -/
theorem hasNoetherianApproximationLE_of_system :
    HasNoetherianApproximationLE B #I X := by
  have hVinf : IsLimit (yoneda.mapCone (Cone.mk Vinf πV)) :=
    isLimitOfPreserves yoneda (isLimitOfIsLimitToScheme hVsch)
  obtain ⟨j₀⟩ := IsCofiltered.nonempty (C := Iᵒᵖ)
  have hR := isPullback_of_isElementaryDistinguishedSquare hX f h winf hwinf ιinf hWVsq
  have hR' := D.isPullback_limitChart_kernel winf hwinf ιinf πU πW πV hwU hιV hWU hWV hVinf
  have hX' : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (limit D.quotients) :=
    isAlgebraicSpace_limit_of_siteContainsBaseChangeLimits B
      (⊤_ Scheme.{u}) B.contains_terminal D.quotients
      (D.siteContainsBaseChangeLimits_quotients πV hVsch) D.isAlgebraicSpace_quotients
      D.isAffineHom_quotients (fun j ↦ isQuasiCompactSpace_of_isFiniteType_viewOverIntegers
        (D.isFiniteType_quotients hamb hamblft j))
  have hfe : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal))) f :=
    presheaf_etale_of_isEtale h.isEtale
  have hsq := D.isPullback_limitChart (yoneda.mapCone (Cone.mk Vinf πV)) hVinf j₀
  have hfs' := presheaf_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal hsq
    (qmap_surjective _ _ _)
  have hfe' := presheaf_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal hsq (qmap_etale _ _ _)
  obtain ⟨e, -⟩ := exists_iso_of_isomorphic_presentations B _ B.contains_terminal hR hR'
    (Iso.refl _) (Category.id_comp _) (Category.id_comp _) hX hX' hfs hfe hfs' hfe'
  exact ⟨NoetherianApproximation.mk (I := I) (diagram := D.quotients)
    (isAlgebraicSpace := D.isAlgebraicSpace_quotients)
    (isAffineHom_map := D.isAffineHom_quotients)
    (isAbsolutelyQuasiSeparated :=
      D.isAbsolutelyQuasiSeparated_quotients hbase hbaseqs hchart hamb hambqs)
    (isFiniteTypeOverIntegers := fun j ↦ D.isFiniteType_quotients hamb hamblft j)
    (π := (Functor.const Iᵒᵖ).map e.hom ≫ (limit.cone D.quotients).π)
    (isLimit := (limit.isLimit D.quotients).ofIsoLimit (Cone.ext e.symm fun j ↦ by simp)),
    D.siteContainsBaseChangeLimits_quotients πV hVsch, le_rfl⟩

end AlgebraicGeometry.Space.GluedEtaleQuotient.System

/-! ### The inductive step -/

namespace AlgebraicGeometry.Space.GluedEtaleQuotient

variable {B : BigFppfSite.{u}}

/-- Let `U ⊆ X` be a quasi-compact open subspace of a quasi-separated algebraic space and `V ⟶ X` a
morphism from a quasi-compact scheme. Then the inverse image of `U` in `V` is quasi-compact. -/
theorem compactSpace_of_isPullback
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hXqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    {U : Subfunctor X} {P V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    (f : yoneda.obj V ⟶ X)
    [CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)]
    (hU : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal U.toFunctor)
    (hUqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal U.toFunctor)
    {w : yoneda.obj P ⟶ U.toFunctor} {ι : yoneda.obj P ⟶ yoneda.obj V}
    (hsq : IsPullback w ι U.ι f) :
    CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj P) :=
  have hf : IsQuasiCompact B (⊤_ Scheme.{u}) B.contains_terminal f :=
    isQuasiCompact_of_isQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal hX hXqs
      (isQuasiCompactSpace_yoneda_obj B (⊤_ Scheme.{u}) B.contains_terminal inferInstance) f
  compactSpace_of_isQuasiCompactSpace_yoneda_obj B (⊤_ Scheme.{u}) B.contains_terminal
    (IsQuasiCompactSpace.of_iso B (⊤_ Scheme.{u}) B.contains_terminal (hf U.toFunctor hU hUqc U.ι)
      hsq.isoPullback.symm)

/-- Let `(U ⊂ X, V ⟶ X)` be an elementary distinguished square and `P = U ×_X V`. If `U` is the
limit of a system of algebraic spaces and `P` that of a system of quasi-compact schemes, étale over
it with cartesian transition squares and of finite type over `ℤ`, then `X` has a Noetherian
approximation; the number of its stages is bounded by that of the system and the size of `V`. -/
private theorem hasNoetherianApproximationLE_of_etaleSchemeSystem
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    {U : Subfunctor X} {V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    (f : yoneda.obj V ⟶ X)
    (h : IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) B.contains_terminal hX U f)
    (hfs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal))) f)
    [CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)]
    [QuasiSeparatedSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)]
    {κ : Cardinal.{u}} (hVsize :
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V).size ≤ κ)
    {P : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} (w : yoneda.obj P ⟶ U.toFunctor)
    (hw : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf w)
    (ι : P ⟶ V) (hWV : IsPullback w (yoneda.map ι) U.ι f)
    [AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map ι)]
    [CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj P)]
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (hI : #I ≤ κ)
    {D : Iᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hD : ∀ i, IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.obj i))
    (hDqs : ∀ i, IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (D.obj i))
    (π : (Functor.const Iᵒᵖ).obj U.toFunctor ⟶ D) (i₀ : I)
    (Ws : (LimitTail I i₀)ᵒᵖ ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
    (ws : Ws ⋙ yoneda ⟶ (Subtype.mono_coe fun i ↦ i₀ ≤ i).functor.op ⋙ D)
    (πW : (Functor.const (LimitTail I i₀)ᵒᵖ).obj P ⟶ Ws)
    (hws : ∀ j, IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (ws.app j))
    (hwsc : ∀ {j j' : (LimitTail I i₀)ᵒᵖ} (e : j ⟶ j'), IsPullback (yoneda.map (Ws.map e))
      (ws.app j) (ws.app j') (((Subtype.mono_coe fun i ↦ i₀ ≤ i).functor.op ⋙ D).map e))
    [hWc : ∀ j, CompactSpace
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj (Ws.obj j))]
    (hWf : ∀ j, LocallyOfFiniteType
      (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj (Ws.obj j))))
    (hWa : ∀ {j j' : (LimitTail I i₀)ᵒᵖ} (e : j ⟶ j'), _root_.AlgebraicGeometry.IsAffineHom
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (Ws.map e)))
    (hπW : ∀ j, IsPullback (yoneda.map (πW.app j)) w (ws.app j) (π.app (op j.unop.1)))
    (hWl : IsLimit ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).mapCone
      (Cone.mk P πW))) :
    HasNoetherianApproximationLE B κ X := by
  classical
  let T := BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal
  let D' : (LimitTail I i₀)ᵒᵈ ⥤ Scheme.{u} := (orderDualEquivalence _).functor ⋙ Ws ⋙ T
  have : ∀ {i j : (LimitTail I i₀)ᵒᵈ} (v : i ⟶ j),
      _root_.AlgebraicGeometry.IsAffineHom (D'.map v) := fun _ ↦ hWa _
  have : ∀ i, CompactSpace (D'.obj i) := fun _ ↦ hWc _
  have : ∀ i, LocallyOfFiniteType (terminal.from (D'.obj i)) := fun _ ↦ hWf _
  have : ∀ i, QuasiCompact (terminal.from (D'.obj i)) := fun _ ↦
    (compactSpace_iff_quasiCompact _).mp inferInstance
  have : CompactSpace ((T.map ι).opensRange : Scheme.{u}) :=
    (T.map ι).isoOpensRange.hom.homeomorph.compactSpace
  obtain ⟨Q, -, hQcard⟩ := exists_finiteTypeApproximation_card_le D' (T.obj V) _
    (opensRangeCone ι πW) (isLimitOpensRangeCone ι πW hWl)
  let _ := Q.indexPreorder
  have _ := Q.indexNonempty
  have _ := Q.indexDirected
  obtain ⟨A, hA, hAJ⟩ := (System.ofExtension Q ws
      (fun i ↦ System.presheaf_etale_of_isEtale (hws i))
        hwsc).hasNoetherianApproximationLE_of_system
    hX f h hfs w hw ι hWV
    { app := fun j ↦ π.app (op (Q.index j.unop).1), naturality := fun a b g ↦ π.naturality _ }
    (chartProjection ι πW Q) (ambientProjection Q) (fun j ↦ (hπW _).w.symm)
    (comp_ambientProjection_app ι πW Q) (fun j ↦ hπW _) (isPullback_ambientProjection ι πW Q)
    (isLimitAmbientProjection Q) (fun j ↦ hD _) (fun j ↦ hDqs _) (fun j ↦ hWc _)
    (compactSpace_ambientSystem Q) (quasiSeparatedSpace_ambientSystem Q)
    (fun j ↦ Q.locallyOfFiniteType _)
  exact ⟨A, hA, hAJ.trans (hQcard.trans (max_le ((Cardinal.mk_subtype_le _).trans hI) hVsize))⟩

/-- Let `(U ⊆ X, f : V ⟶ X)` be an elementary distinguished square of quasi-separated algebraic
spaces over `Spec ℤ`, with `f` surjective, `V` a quasi-compact and quasi-separated scheme and `U`
quasi-compact. If `U` has a Noetherian approximation with at most `κ` stages, `κ` at least the size
of `V`, whose inverse system satisfies the site convention, then so does `X`. -/
theorem hasNoetherianApproximationLE_of_isElementaryDistinguishedSquare
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hXqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    {U : Subfunctor X} {V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    (f : yoneda.obj V ⟶ X)
    (h : IsElementaryDistinguishedSquare B (⊤_ Scheme.{u}) B.contains_terminal hX U f)
    (hfs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal))) f)
    [CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)]
    [QuasiSeparatedSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V)]
    {κ : Cardinal.{u}} (hVsize :
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj V).size ≤ κ)
    (hUqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal U.toFunctor)
    (hU : HasNoetherianApproximationLE B κ U.toFunctor) :
    HasNoetherianApproximationLE B κ X := by
  let T := BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal
  have hO := h.isOpenSubspace.2
  have hWV := hO.rep.isPullback f
  have _ : AlgebraicGeometry.IsOpenImmersion (T.map (hO.rep.snd f)) := hO.property_snd f
  have hw : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T).presheaf
      (hO.rep.fst f) := presheaf_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal hWV.flip
        (System.presheaf_etale_of_isEtale h.isEtale)
  have _ : CompactSpace (T.obj (hO.rep.pullback f)) :=
    compactSpace_of_isPullback hX hXqs f h.isOpenSubspace.1 hUqc hWV
  have _ : QuasiSeparatedSpace (T.obj (hO.rep.pullback f)) :=
    quasiSeparatedSpace_of_quasiSeparated (T.map (hO.rep.snd f))
  obtain ⟨A, hconvA, hAI⟩ := hU
  let _ := A.preorder
  let _ := A.nonempty
  let _ := A.isDirected
  obtain ⟨i₀, Ws, ws, πW, hws, hwsc, hWc, hWf, hWa, -, hπW, ⟨hWl⟩⟩ :=
    exists_etaleSchemeSystem_of_isLimit A.diagram hconvA A.isAlgebraicSpace A.isAffineHom_map
      (fun i ↦ System.isQuasiCompactSpace_of_isFiniteType_viewOverIntegers
        (A.isFiniteTypeOverIntegers i))
      A.isAbsolutelyQuasiSeparated A.isFiniteTypeOverIntegers A.π A.isLimit (hO.rep.pullback f)
      inferInstance inferInstance (hO.rep.fst f)
      ((isEtale_iff_presheaf_of_yoneda B (⊤_ Scheme.{u}) B.contains_terminal _).mpr hw)
  exact hasNoetherianApproximationLE_of_etaleSchemeSystem hX f h hfs hVsize _ hw _ hWV hAI
    A.isAlgebraicSpace A.isAbsolutelyQuasiSeparated A.π i₀ Ws ws πW hws hwsc hWf hWa hπW hWl

end AlgebraicGeometry.Space.GluedEtaleQuotient

/-! ### The induction over a finite filtration by quasi-compact open subspaces -/

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}}

/-- A subfunctor `V` contained in a subfunctor `U` is isomorphic to its inverse image in `U`. -/
private def subfunctorIsoPreimageOfLE {C : Type*} [Category* C] {F : C ⥤ Type u}
  {V U : Subfunctor F}
    (hle : V ≤ U) : V.toFunctor ≅ (V.preimage U.ι).toFunctor :=
  have h : Subfunctor.range (Subfunctor.homOfLe hle) = V.preimage U.ι := by
    ext Y x
    refine ⟨?_, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact y.2
  asIso (Subfunctor.toRange (Subfunctor.homOfLe hle)) ≪≫ eqToIso (congrArg Subfunctor.toFunctor h)

/-- The empty algebraic space is quasi-compact. -/
private theorem isQuasiCompactSpace_initialObj :
    IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal
    (yoneda.obj (BigFppfOver.empty B (⊤_ Scheme.{u}) B.contains_terminal)) :=
  have : IsEmpty ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
      (BigFppfOver.empty B (⊤_ Scheme.{u}) B.contains_terminal)) :=
        inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
  isQuasiCompactSpace_yoneda_obj B (⊤_ Scheme.{u}) B.contains_terminal inferInstance

/-- A quasi-compact and quasi-separated algebraic space over `Spec ℤ` with a surjective étale atlas
by an object `A` of the site has a Noetherian approximation whose inverse system satisfies the site
convention and has at most `max ℵ₀ (size A)` stages. -/
theorem hasNoetherianApproximationLE_of_etaleAtlas
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    (A : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) (a : yoneda.obj A ⟶ X)
    (haSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf a)
    (haEtale : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal a) :
    HasNoetherianApproximationLE B
      (max ℵ₀ ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A).size) X := by
  obtain ⟨n, U, V, f, hU0, -, ⟨eUn⟩, hUopen, hUle, hstep⟩ :=
    exists_finiteFiltration_isElementaryDistinguishedSquare B
      (⊤_ Scheme.{u}) B.contains_terminal X hX hqc hqs
      A a haSurj haEtale
  set κ := max ℵ₀ ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A).size
  have hempty : HasNoetherianApproximationLE B κ
      (yoneda.obj (BigFppfOver.empty B (⊤_ Scheme.{u}) B.contains_terminal)) :=
    hasNoetherianApproximationLE_initialObj (Cardinal.one_le_aleph0.trans (le_max_left _ _))
  have key : ∀ m, m ≤ n → HasNoetherianApproximationLE B κ (U m).toFunctor := by
    intro m hm
    refine Nat.decreasingInduction
      (motive := fun m _ ↦ HasNoetherianApproximationLE B κ (U m).toFunctor)
      (fun m hm ih ↦ ?_) (hempty.ofIso eUn.symm) hm
    obtain ⟨⟨hW, hsq⟩, hfs, -, hVc, hVsep, hVsize, hUqc⟩ := hstep ⟨m, hm⟩
    have hUqc' : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal
      (U (m + 1)).toFunctor := by
      rcases Nat.lt_or_ge (m + 1) n with h' | h'
      · exact (hstep ⟨m + 1, h'⟩).2.2.2.2.2.2
      · obtain rfl : m + 1 = n := le_antisymm hm h'
        exact isQuasiCompactSpace_initialObj.of_iso B (⊤_ Scheme.{u}) B.contains_terminal eUn.symm
    have _ := hVc
    have e := subfunctorIsoPreimageOfLE (hUle m hm)
    exact GluedEtaleQuotient.hasNoetherianApproximationLE_of_isElementaryDistinguishedSquare
      hW (isAbsolutelyQuasiSeparated_of_mono _ _ _ hW (U m).ι inferInstance hqs) (f ⟨m, hm⟩) hsq
      hfs hVsize (hUqc'.of_iso B (⊤_ Scheme.{u}) B.contains_terminal e) (ih.ofIso e)
  have h0 := key 0 (Nat.zero_le n)
  rw [hU0] at h0
  exact h0.ofIso (asIso (⊤ : Subfunctor X).ι)

/-- A quasi-compact and quasi-separated algebraic space over `Spec ℤ` with a surjective étale atlas
by an object of the site has a Noetherian approximation whose inverse system satisfies the site
convention. -/
theorem hasConventionalNoetherianApproximation_of_etaleAtlas
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    (A : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) (a : yoneda.obj A ⟶ X)
    (haSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf a)
    (haEtale : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal a) :
    HasConventionalNoetherianApproximation B X :=
  let ⟨A', hA', _⟩ :=
    hasNoetherianApproximationLE_of_etaleAtlas hX hqc hqs A a haSurj haEtale
  ⟨A', hA'⟩

/-- A quasi-compact and quasi-separated algebraic space over `Spec ℤ` with a surjective étale atlas
by a scheme smaller than the cofinality of the size cutoff has a small Noetherian approximation. -/
@[stacks 07SU "for a space with an étale atlas that is small for the site"]
theorem hasSmallNoetherianApproximation_of_etaleAtlas
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqc : IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal X)
    (hqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal X)
    (A : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) (a : yoneda.obj A ⟶ X)
    (haSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf a)
    (haEtale : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal a)
    (hA : ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A).size
      < B.cutoff.ord.cof) :
    HasSmallNoetherianApproximation B (⊤_ Scheme.{u}) B.contains_terminal X :=
  (hasNoetherianApproximationLE_of_etaleAtlas hX hqc hqs A a haSurj
    haEtale).hasSmallNoetherianApproximation (max_lt B.aleph0_lt_cutoff_cof hA)

end AlgebraicGeometry.Space

end
