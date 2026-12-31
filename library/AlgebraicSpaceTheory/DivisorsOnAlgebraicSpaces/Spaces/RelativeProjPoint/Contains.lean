/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/Contains.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Size.RelativeProjPieceBound
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Algebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroQuasiCompact
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.Schemes.Size.PullbackModuleSections

/-!
# The relative Proj over a scheme point lies in the site

Let `𝒜` be a graded algebra on an algebraic space `X` and `f : T ⟶ X` a point with `T` in the site.
Then `Proj_T(f^*𝒜)` lies in the site: the sections of `f^*𝒜` over all opens of `T` are bounded by
one cardinal below the cutoff.  To see this, one compares with the sections over a chart of `X` that
is a disjoint union of affine schemes.

## Main results

* `AlgebraicGeometry.Space.exists_mk_modulePullback_sections_le`: the bound for the pullback of a
  quasi-coherent module.
* `AlgebraicGeometry.Space.RelativeProjSituation.contains_relativeProj_pointAlgebra`: the relative
  Proj lies in the site.

## References

* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 000H](https://stacks.math.columbia.edu/tag/000H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal TopologicalSpace

universe u

namespace AlgebraicGeometry

section Coproduct

variable {I : Type u} {Y : I → Scheme.{u}} {Z : Scheme.{u}} (j : ∀ i, Y i ⟶ Z)
  (e : (∐ Y) ≅ Z) (hje : ∀ i, Sigma.ι Y i ≫ e.hom = j i)

include hje in
/-- The summands of a coproduct of schemes cover it. -/
theorem iSup_opensRange_eq_top_of_sigma_iso [∀ i, IsOpenImmersion (j i)] :
    ⨆ i, (j i).opensRange = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨z, hz⟩ := (sigmaOpenCover Y).covers (e.inv y)
  let k : I := (sigmaOpenCover Y).idx (e.inv y)
  refine Opens.mem_iSup.mpr ⟨k, show Y k from z, ?_⟩
  have hz' : (Sigma.ι Y k) (show Y k from z) = e.inv y := hz
  change (j k) (show Y k from z) = y
  rw [← hje k, Scheme.Hom.comp_apply, hz', ← Scheme.Hom.comp_apply, e.inv_hom_id]
  exact congr($(Scheme.Hom.id_base Z) y)

include hje in
/-- Distinct summands of a coproduct of schemes are disjoint. -/
theorem disjoint_opensRange_of_sigma_iso [∀ i, IsOpenImmersion (j i)] {i k : I} (hik : i ≠ k) :
    Disjoint (j i).opensRange (j k).opensRange := by
  rw [← Opens.coe_disjoint, Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange,
    Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
  have h : (Sigma.ι Y i) z = (Sigma.ι Y k) z' := by
    have h2 := congrArg (fun x ↦ e.inv x) hz'
    simp only [← hje, ← Scheme.Hom.comp_apply, Category.assoc, e.hom_inv_id,
      Category.comp_id] at h2
    exact h2.symm
  exact hik (congrArg Sigma.fst ((sigmaι_eq_iff Y i k z z').mp h))

include hje in
/-- A module on a coproduct of schemes has at least as many global sections as sections over a
summand. -/
theorem mk_sections_opensRange_le_of_sigma_iso [∀ i, IsOpenImmersion (j i)] (N : Z.Modules)
    (i : I) : #Γ(N, (j i).opensRange) ≤ #Γ(N, ⊤) := by
  have hbot : (j i).opensRange ⊓ ⨆ k : {k // k ≠ i}, (j k).opensRange = ⊥ := by
    rw [inf_iSup_eq]
    exact iSup_eq_bot.2 fun k ↦ disjoint_iff.1
      (disjoint_opensRange_of_sigma_iso j e hje (Ne.symm k.2))
  have htop : (j i).opensRange ⊔ ⨆ k : {k // k ≠ i}, (j k).opensRange = ⊤ := by
    rw [eq_top_iff, ← iSup_opensRange_eq_top_of_sigma_iso j e hje]
    refine iSup_le fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hk
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun k : {k // k ≠ i} ↦ (j k).opensRange) ⟨k, hk⟩)
  have h := Scheme.Modules.mk_sections_le_of_inf_eq_bot N hbot
  rwa [htop] at h

end Coproduct

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Isomorphic modules have equally many sections. -/
private theorem mk_sections_eq_of_iso {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} {M N : SheafOfModules R} (e : M ≅ N) (U : Cᵒᵖ) :
    #(M.val.obj U) = #(N.val.obj U) :=
  Cardinal.mk_congr ((SheafOfModules.evaluation _ U ⋙ forget₂ _ AddCommGrpCat).mapIso
    e).addCommGroupIsoToAddEquiv.toEquiv

/-- The restriction of a module `N` to the scheme of an étale chart has as many sections over an
open as `N` has over the corresponding chart. -/
theorem mk_restrictToChart_sections (X : AlgebraicSpaces B S hS)
    (N : Modules.{u, u} B S hS X.1 X.2) (A : SmallEtale B S hS X.1)
    (O : (chartScheme A).Opens) :
    #Γ(restrictToChart B S hS X.2 N A, O) =
      #(N.val.obj (op ((openChartFunctor B S hS X.1 A).obj O))) := by
  have := isContinuous_openChartFunctor B S hS X A
  rw [restrictToChart_eq_restrictToChartScheme]
  exact mk_sections_eq_of_iso (restrictToChartSchemeIsoPushforward B S hS X.2 A N) _

/-- The restriction of sections along a surjective morphism of étale charts is injective. -/
theorem injective_val_map_of_surjective (X : AlgebraicSpaces B S hS)
    (N : Modules.{u, u} B S hS X.1 X.2) {P W : SmallEtale B S hS X.1} (c : P ⟶ W)
    (hc : Surjective ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map c))) :
    Function.Injective (N.val.map c.op) := by
  intro s t hst
  have hsep := DCAG.SheafOfModules.isSeparated_presheaf N _
    (sieve_generate_singleton_chart_mem_topology B S hS X.1 c hc)
  exact (Presieve.isSeparatedFor_iff_generate.mpr hsep).ext fun _ _ hg ↦ by
    cases hg
    exact hst

/-- An algebraic space has a surjective étale chart with an affine open cover such that each module
on the chart has at least as many global sections as sections over a member of the cover. -/
private theorem exists_smallEtale_isAffineOpen_cover (X : AlgebraicSpaces B S hS) :
    ∃ (V : SmallEtale B S hS X.1) (I : Type u) (O : I → (chartScheme V).Opens),
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf V.1.hom ∧
      (∀ i, IsAffineOpen (O i)) ∧ ⨆ i, O i = ⊤ ∧
      ∀ (N : (chartScheme V).Modules) (i : I), #Γ(N, O i) ≤ #Γ(N, ⊤) := by
  obtain ⟨U, u, I, W, j, e, hsurj, het, hWaff, hje, hjimm, -, -⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS X.1 X.2
  have : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i)) := hjimm
  exact ⟨⟨CostructuredArrow.mk u, het⟩, I,
    fun i ↦ ((BigFppfOver.toScheme B S hS).map (j i)).opensRange, hsurj,
    fun i ↦ have := hWaff i; isAffineOpen_opensRange _,
    iSup_opensRange_eq_top_of_sigma_iso (fun i ↦ (BigFppfOver.toScheme B S hS).map (j i)) e hje,
    fun N i ↦ mk_sections_opensRange_le_of_sigma_iso
      (fun i ↦ (BigFppfOver.toScheme B S hS).map (j i)) e hje N i⟩

/-- Let `W` be a chart of `T` that is surjective, and `P` a module on its scheme that is isomorphic
to the restriction of a module `M` on `T`.  Then `M` has at most as many sections over an open `Ω`
of `T` as `P` has over the inverse image of `Ω`. -/
private theorem mk_sections_selfOpens_le (T : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    {W : SmallEtale B S hS (yoneda.obj T)} (g : W ⟶ idEtaleChart B S hS T)
    (hg : Surjective (chartSchemeMap g)) {P : (chartScheme W).Modules}
    (e : P ≅ restrictToChart B S hS (yonedaSpace B S hS T).2 M W)
    (Ω : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    #(M.val.obj (op ((selfOpensFunctor B S hS T).obj Ω))) ≤ #Γ(P, chartSchemeMap g ⁻¹ᵁ Ω) := by
  refine le_of_eq_of_le (congrArg (fun x ↦ #(M.val.obj (op x)))
    (selfOpensFunctor_obj B S hS T Ω)) ?_
  calc #(M.val.obj (op ((openChartFunctor B S hS (yoneda.obj T) (idEtaleChart B S hS T)).obj Ω)))
      ≤ #(M.val.obj (op ((openChartFunctor B S hS (yoneda.obj T) W).obj
          (chartSchemeMap g ⁻¹ᵁ Ω)))) :=
        Cardinal.mk_le_of_injective (injective_val_map_of_surjective (yonedaSpace B S hS T) M
          (openChartRestrict B S hS (yoneda.obj T) g Ω) (IsZariskiLocalAtTarget.restrict hg Ω))
    _ = #Γ(restrictToChart B S hS (yonedaSpace B S hS T).2 M W, chartSchemeMap g ⁻¹ᵁ Ω) :=
        (mk_restrictToChart_sections (yonedaSpace B S hS T) M W _).symm
    _ = #Γ(P, chartSchemeMap g ⁻¹ᵁ Ω) := (mk_sections_eq_of_iso e _).symm

/-- Let `M` be a quasi-coherent module on `X` whose sections over each étale chart are fewer than
`B.cutoff`, and `f : T ⟶ X` a scheme point.  Then the sections of `f^*M` over the opens of `T` are
bounded by one cardinal below `B.cutoff`. -/
theorem exists_mk_modulePullback_sections_le (X : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (hbound : ∀ U : (SmallEtale B S hS X.1)ᵒᵖ, HasCardinalLT (M.val.obj U) B.cutoff)
    (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X.1) :
    ∃ c < B.cutoff, ∀ O : ((BigFppfOver.toScheme B S hS).obj T).Opens,
      #(((modulePullback B S hS (pointHom f)).obj M).val.obj
        (op ((selfOpensFunctor B S hS T).obj O))) ≤ c := by
  obtain ⟨V, I, O, hsurj, hOaff, hcov, hcO⟩ := exists_smallEtale_isAffineOpen_cover X
  let hf := V.2.rep
  let P' := hf.pullback f
  let snd : P' ⟶ T := hf.snd f
  let fst' : P' ⟶ V.1.left := hf.fst' f
  have hw : yoneda.map fst' ≫ V.1.hom = yoneda.map snd ≫ f := (hf.isPullback' f).w
  let W : SmallEtale B S hS (yoneda.obj T) := ⟨CostructuredArrow.mk (yoneda.map snd),
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ snd).2 (V.2.property_snd f)⟩
  let ebc := chartRestrictionBaseChangeIso B S hS (pointHom f) M hM V W fst' hw
  let P := restrictToChart B S hS X.2 M V
  have : P.IsQuasicoherent :=
    isQuasicoherent_restrictToChart_of_isQuasicoherentOnSite B S hS X M hM V
  have hc : #Γ(P, ⊤) < B.cutoff := by
    rw [mk_restrictToChart_sections]
    exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1 (hbound _)
  set Y := (BigFppfOver.toScheme B S hS).obj P'
  have hY : Y.size < B.cutoff := P'.left.property
  let g : W ⟶ idEtaleChart B S hS T :=
    ObjectProperty.homMk (CostructuredArrow.homMk snd (Category.comp_id _))
  exact ⟨max Y.size #Γ(P, ⊤) ^ Y.size, power_lt_of_isStrongPrelimit B.aleph0_lt_cutoff
    B.cutoff_isStrongPrelimit (max_lt hY hc) hY, fun Ω ↦
      (mk_sections_selfOpens_le T _ g (hsurj.property_snd f) ebc Ω).trans
        (Scheme.Modules.mk_sections_pullback_le _ P O hOaff hcov (hcO P) _)⟩

namespace RelativeProjSituation

variable (s : RelativeProjSituation.{u, u})

/-- The sections of each piece of `f^*𝒜` over the opens of `T` are bounded by one cardinal below the
cutoff. -/
theorem exists_mk_sectionPieces_pointAlgebra_le
    (T : BigFppfOver s.site s.base s.containsBase) (f : yoneda.obj T ⟶ s.space.1) (n : ℕ) :
    ∃ c < s.site.cutoff, ∀ V : ((BigFppfOver.toScheme s.site s.base s.containsBase).obj T).Opens,
      #((s.pointAlgebra T f).sectionPieces V n) ≤ c := by
  rw [pointAlgebra_def]
  apply exists_mk_modulePullback_sections_le s.space (s.algebra.piece n) (s.isQuasicoherent n)
    (s.sections_hasCardinalLT n) T f

/-- The relative Proj of `f^*𝒜` lies in the site. -/
theorem contains_relativeProj_pointAlgebra
    (T : BigFppfOver s.site s.base s.containsBase) (f : yoneda.obj T ⟶ s.space.1) :
    s.site.Contains
      (DCAG.AlgebraicGeometry.RelativeProj.relativeProj (s.pointAlgebra T f)).scheme := by
  choose c hc hpiece using s.exists_mk_sectionPieces_pointAlgebra_le T f
  exact DCAG.AlgebraicGeometry.RelativeProjSize.contains_relativeProj_of_pieces_degreewise
    s.site (s.pointAlgebra T f) T.left.property c hc fun n V _ ↦ hpiece n V

end RelativeProjSituation

end AlgebraicGeometry.Space

end
