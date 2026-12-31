/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/GluedCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedFinitePresentationEmbedding
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CommonBlowup
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatteningMorphism
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionDenseOpenInSchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfFiniteTypeOverIntegers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Valuative.ClosedPointGeneric
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.GluedValuativeStep
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.HasCompactification
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.OffDiagonalClosure
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.SeparatedPushoutAlongChart

/-!
# A compactification from two spaces through which valuation rings extend

Let `U` be separated and of finite type over a quasi-compact and quasi-separated algebraic space
`Y`, and open in two algebraic spaces `W₁` and `W₂` separated and of finite type over `Y`.  Let
every morphism from the fraction field of a valuation ring to `U` over `Y` extend to `W₁` or to
`W₂`, after an extension of valuation rings.  Then `U` has a compactification over `Y`.

## Main results

* `AlgebraicGeometry.Space.ValuativeSquare.exists_lift_of_isProper`: extensions over valuation rings
  lift through a proper morphism and into a closed subspace
* `AlgebraicGeometry.Space.hasCompactification_of_forall_exists_lift`: the compactification

## References

* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
* [Stacks Project, Tag 088Q](https://stacks.math.columbia.edu/tag/088Q)
* [Stacks Project, Tag 088G](https://stacks.math.columbia.edu/tag/088G)
* [Stacks Project, Tag 089G](https://stacks.math.columbia.edu/tag/089G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- Let `b : W' ⟶ W₀` be proper, `i : W' ⟶ W` a morphism over `Y`, `u₀ : U ⟶ W'`, and `I ⊆ W` a
closed subspace through which `u₀ ≫ i` factors as `ū`.  If `h : Spec A ⟶ W₀` extends `γ ≫ u₀ ≫ b`
over `σ`, then after a dominating extension there is a morphism `Spec A ⟶ I` which extends `γ ≫ ū`
over `σ`. -/
theorem ValuativeSquare.exists_lift_of_isProper {U W₀ W' W Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
    (hW₀ : IsAlgebraicSpace B S hS W₀) (hW' : IsAlgebraicSpace B S hS W')
    (hW : IsAlgebraicSpace B S hS W) {b : W' ⟶ W₀} (hb : IsProper B S hS b) {i : W' ⟶ W}
    {g : W ⟶ Y} {g₀ : W₀ ⟶ Y} (hig : i ≫ g = b ≫ g₀) {u₀ : U ⟶ W'} (I : Subfunctor W)
    (hI : IsClosedSubspace B S hS I) {ū : U ⟶ I.toFunctor} (hū : ū ≫ I.ι = u₀ ≫ i)
    (γ : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
    (σ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ Y)
    (h : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ W₀)
    (hh₁ : yoneda.map q.fracHom ≫ h = γ ≫ u₀ ≫ b) (hh₂ : h ≫ g₀ = σ) :
    ∃ (e : q.DominatingExtension)
      (φ : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ I.toFunctor),
      yoneda.map e.square.fracHom ≫ φ = yoneda.map e.genericOver ≫ γ ≫ ū ∧
        φ ≫ I.ι ≫ g = yoneda.map e.specialOver ≫ σ := by
  have : Mono I.ι := mono_of_isClosedImmersion B S hS _ hI.2
  have hbE : ValuativeCriterion.Existence b :=
    valuativeCriterion_existence_of_isQuasiSeparated_of_universallyClosed hW' hW₀ b
      (isQuasiSeparated_of_isSeparated B S hS hb.1) hb.2.2
  obtain ⟨e, φ, hφgen, hφsp⟩ := exists_dominatingExtension_lift_of_existence q b hbE
    (γ ≫ u₀) h (by rw [Category.assoc, hh₁])
  have hred : HasEtaleLocalProperty B S hS
      (yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base))
      (fun T : Scheme.{u} ↦ IsReduced T) := by
    refine hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _) ?_
    change IsReduced (Spec (.of e.square.R))
    infer_instance
  have hIcl : IsClosed (Set.range (pointsMap B S hS _ I.ι)) :=
    isClosed_range_pointsMap_of_isProper B S hS hW
      (isProper_of_isClosedImmersion B S hS hI.1 hW _ hI.2)
  obtain ⟨φ', hφ'⟩ := (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hW
    (isAlgebraicSpace_yoneda B S hS _) I hI hred (φ ≫ i)).2 (by
      refine (e.square.range_subset_closure_range_fracHom_comp (φ ≫ i)).trans
        (closure_minimal ?_ hIcl)
      rintro _ ⟨x, rfl⟩
      refine ⟨pointsMap B S hS _ (yoneda.map e.genericOver ≫ γ ≫ ū) x, ?_⟩
      rw [← pointsMap_comp_apply, reassoc_of% hφgen]
      simp only [Category.assoc, hū])
  refine ⟨e, φ', ?_, ?_⟩
  · refine (cancel_mono I.ι).1 ?_
    rw [Category.assoc, hφ', reassoc_of% hφgen]
    simp only [Category.assoc, hū]
  · rw [reassoc_of% hφ', hig, reassoc_of% hφsp, hh₂]

/-- Let `g : W ⟶ Y` be separated and of finite type and `u : U ⟶ W` an open immersion with `U ⟶ W ⟶
Y` of finite type.  If every morphism from the fraction field of a valuation ring to `U` over `Y`
extends to the scheme-theoretic image of `u`, after a dominating extension, then this image is a
compactification of `U` over `Y`. -/
private theorem hasCompactification_of_forall_exists_lift_schemeTheoreticImage
    {U W Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hW : IsAlgebraicSpace B S hS W) (hY : IsAlgebraicSpace B S hS Y) {p : U ⟶ Y}
    (hpft : IsFiniteType B S hS p) {u : U ⟶ W} {g : W ⟶ Y} (hug : u ≫ g = p)
    (hu : IsOpenImmersion B S hS u) (hgsep : IsSeparated B S hS g) (hgft : IsFiniteType B S hS g)
    (hval : ∀ {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
      (γ : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
      (σ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ Y),
      γ ≫ p = yoneda.map q.fracHom ≫ σ →
      ∃ (e : q.DominatingExtension)
        (φ : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶
          (schemeTheoreticImageSubfunctor B S hS u).toFunctor),
        yoneda.map e.square.fracHom ≫ φ =
            yoneda.map e.genericOver ≫ γ ≫ toSchemeTheoreticImage B S hS u ∧
          φ ≫ (schemeTheoreticImageSubfunctor B S hS u).ι ≫ g = yoneda.map e.specialOver ≫ σ) :
    HasCompactification B S hS p := by
  have huqc : IsQuasiCompact B S hS u :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS u g hU hY (by rw [hug]; exact hpft.2)
      (isQuasiSeparated_of_isSeparated B S hS hgsep)
  obtain ⟨hopen, -, -, -, hdense⟩ :=
    isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced B S hS hU hW u
      (isImmersion_of_isOpenImmersion B S hS hu) (Or.inl huqc)
  have hIc := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS u hW
  have : Mono (schemeTheoreticImageSubfunctor B S hS u).ι :=
    mono_of_isClosedImmersion B S hS _ hIc.2
  have hūι := toSchemeTheoreticImage_ι B S hS u
  have hūqc : IsQuasiCompact B S hS (toSchemeTheoreticImage B S hS u) :=
    IsQuasiCompact.of_comp_mono B S hS _ (schemeTheoreticImageSubfunctor B S hS u).ι
      (by rwa [hūι])
  have hIP := isProper_of_isClosedImmersion B S hS hIc.1 hW _ hIc.2
  have hgIsep := isSeparated_comp B S hS _ _ hIP.1 hgsep
  have hgIft := isFiniteType_comp' B S hS _ _ hW hY hIP.2.1 hgft
  refine ⟨_, _, _, hIc.1, hopen, hūqc, IsProper.mk' B S hS hgIsep hgIft ?_,
    by rw [reassoc_of% hūι, hug]⟩
  refine universallyClosed_of_refinedValuativeCriterion B S hS hU hIc.1 hY _ _ hgIft.2 hūqc hdense
    (fun q _ _ ↦ valuativeCriterion_uniqueness_of_isSeparated _ hgIsep q) fun q γ hγ ↦ ?_
  obtain ⟨e, φ, hφgen, hφsp⟩ := hval q γ q.special
    (by rw [← q.comm, ← hγ, Category.assoc, reassoc_of% hūι, hug])
  exact ⟨e, ⟨⟨φ, by rw [hφgen, hγ, e.generic_comm], by rw [hφsp, e.special_comm]⟩⟩⟩

/-- Two algebraic spaces `W₁` and `W₂` separated and of finite type over `Y`, in which `U` is open,
have proper modifications `W₁'` and `W₂'` over `Y` to which `U` lifts and which map to one algebraic
space `W` separated and of finite type over `Y`, in which `U` is open. -/
private theorem exists_isProper_isOpenImmersion_of_isOpenImmersion
    {Y U W₁ W₂ : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    {p : U.1 ⟶ Y.1} (hpft : IsFiniteType B S hS p) (a₁ : U ⟶ W₁) (a₂ : U ⟶ W₂)
    (ha₁ : IsOpenImmersion B S hS a₁.hom) (ha₂ : IsOpenImmersion B S hS a₂.hom)
    (g₁ : W₁ ⟶ Y) (g₂ : W₂ ⟶ Y) (hg₁sep : IsSeparated B S hS g₁.hom)
    (hg₁ft : IsFiniteType B S hS g₁.hom) (hg₂sep : IsSeparated B S hS g₂.hom)
    (hg₂ft : IsFiniteType B S hS g₂.hom) (hp₁ : a₁.hom ≫ g₁.hom = p) (hp₂ : a₂.hom ≫ g₂.hom = p) :
    ∃ (W₁' W₂' W : AlgebraicSpaces B S hS) (b₁ : W₁'.1 ⟶ W₁.1) (b₂ : W₂'.1 ⟶ W₂.1)
      (i₁ : W₁'.1 ⟶ W.1) (i₂ : W₂'.1 ⟶ W.1) (g : W.1 ⟶ Y.1) (u₁ : U.1 ⟶ W₁'.1) (u₂ : U.1 ⟶ W₂'.1),
      IsProper B S hS b₁ ∧ IsProper B S hS b₂ ∧ IsSeparated B S hS g ∧ IsFiniteType B S hS g ∧
        i₁ ≫ g = b₁ ≫ g₁.hom ∧ i₂ ≫ g = b₂ ≫ g₂.hom ∧ u₁ ≫ b₁ = a₁.hom ∧ u₂ ≫ b₂ = a₂.hom ∧
        u₁ ≫ i₁ = u₂ ≫ i₂ ∧ IsOpenImmersion B S hS (u₁ ≫ i₁) := by
  obtain ⟨W₁', W₂', W, b₁, b₂, i₁, i₂, g, u₁, u₂, hb₁, hb₂, hi₁, -, hgsep, hgft, hig₁, hig₂,
    hub₁, hub₂, hu, hu₁o, -⟩ := exists_isAdmissibleBlowup_isOpenImmersion_of_isOpenImmersion
      g₁ g₂ a₁ a₂ hYqc hYqs ha₁ ha₂ (by ext1; exact hp₁.trans hp₂.symm)
      (by rwa [ObjectProperty.FullSubcategory.comp_hom, hp₁]) hg₁ft hg₁sep hg₂ft hg₂sep
  exact ⟨W₁', W₂', W, b₁.hom, b₂.hom, i₁.hom, i₂.hom, g.hom, u₁.hom, u₂.hom, hb₁.isProper,
    hb₂.isProper, hgsep, hgft, congrArg (·.hom) hig₁, congrArg (·.hom) hig₂, congrArg (·.hom) hub₁,
    congrArg (·.hom) hub₂, congrArg (·.hom) hu, isOpenImmersion_comp B S hS _ _ hu₁o hi₁⟩

/-- Let `Y` be quasi-compact and quasi-separated, `p : U ⟶ Y` of finite type, and `aᵢ : U ⟶ Wᵢ` open
immersions over `Y` into algebraic spaces separated and of finite type over `Y`.  If every `γ : Spec
K ⟶ U` which is compatible with `σ : Spec A ⟶ Y`, for `A` a valuation ring with fraction field `K`,
extends after a dominating extension to `Spec A ⟶ W₁` or to `Spec A ⟶ W₂` over `σ`, then `U` has a
compactification over `Y`. -/
theorem hasCompactification_of_forall_exists_lift
    {Y U W₁ W₂ : AlgebraicSpaces B S hS} (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) {p : U.1 ⟶ Y.1}
    (hpft : IsFiniteType B S hS p) (a₁ : U ⟶ W₁) (a₂ : U ⟶ W₂)
    (ha₁ : IsOpenImmersion B S hS a₁.hom) (ha₂ : IsOpenImmersion B S hS a₂.hom)
    (g₁ : W₁ ⟶ Y) (g₂ : W₂ ⟶ Y) (hg₁sep : IsSeparated B S hS g₁.hom)
    (hg₁ft : IsFiniteType B S hS g₁.hom) (hg₂sep : IsSeparated B S hS g₂.hom)
    (hg₂ft : IsFiniteType B S hS g₂.hom) (hp₁ : a₁.hom ≫ g₁.hom = p) (hp₂ : a₂.hom ≫ g₂.hom = p)
    (hval : ∀ {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
      (γ : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U.1)
      (σ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ Y.1),
      γ ≫ p = yoneda.map q.fracHom ≫ σ →
      ∃ e : q.DominatingExtension,
        (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₁.1,
          yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ a₁.hom ∧
            h ≫ g₁.hom = yoneda.map e.specialOver ≫ σ) ∨
        (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₂.1,
          yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ a₂.hom ∧
            h ≫ g₂.hom = yoneda.map e.specialOver ≫ σ)) :
    HasCompactification B S hS p := by
  obtain ⟨W₁', W₂', W, b₁, b₂, i₁, i₂, g, u₁, u₂, hb₁, hb₂, hgsep, hgft, hig₁, hig₂, hub₁, hub₂,
    hu, huo⟩ := exists_isProper_isOpenImmersion_of_isOpenImmersion hYqc hYqs hpft a₁ a₂ ha₁ ha₂
      g₁ g₂ hg₁sep hg₁ft hg₂sep hg₂ft hp₁ hp₂
  refine hasCompactification_of_forall_exists_lift_schemeTheoreticImage U.2 W.2 Y.2 hpft
    (u := u₁ ≫ i₁) (g := g) (by rw [Category.assoc, hig₁, reassoc_of% hub₁, hp₁]) huo hgsep hgft
    fun q γ σ hγσ ↦ ?_
  have hIc := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (u₁ ≫ i₁) W.2
  have hūι := toSchemeTheoreticImage_ι B S hS (u₁ ≫ i₁)
  obtain ⟨e, hcase⟩ := hval q γ σ hγσ
  obtain ⟨e', φ, hφgen, hφsp⟩ : ∃ (e' : e.square.DominatingExtension)
      (φ : yoneda.obj (siteObject B S hS e'.square.ring_mem e'.square.base) ⟶
        (schemeTheoreticImageSubfunctor B S hS (u₁ ≫ i₁)).toFunctor),
      yoneda.map e'.square.fracHom ≫ φ = yoneda.map e'.genericOver ≫
          (yoneda.map e.genericOver ≫ γ) ≫ toSchemeTheoreticImage B S hS (u₁ ≫ i₁) ∧
        φ ≫ (schemeTheoreticImageSubfunctor B S hS (u₁ ≫ i₁)).ι ≫ g =
          yoneda.map e'.specialOver ≫ yoneda.map e.specialOver ≫ σ := by
    rcases hcase with ⟨h, hh₁, hh₂⟩ | ⟨h, hh₁, hh₂⟩
    · exact e.square.exists_lift_of_isProper W₁.2 W₁'.2 W.2 hb₁ hig₁ _ hIc hūι
        (yoneda.map e.genericOver ≫ γ) _ h (by rw [hh₁, hub₁, Category.assoc]) hh₂
    · exact e.square.exists_lift_of_isProper W₂.2 W₂'.2 W.2 hb₂ hig₂ _ hIc (hūι.trans hu)
        (yoneda.map e.genericOver ≫ γ) _ h (by rw [hh₁, hub₂, Category.assoc]) hh₂
  refine ⟨e.trans e', φ, hφgen.trans ?_, hφsp.trans ?_⟩
  · change _ = yoneda.map (e'.genericOver ≫ e.genericOver) ≫ γ ≫ _
    simp only [Functor.map_comp, Category.assoc]
  · change _ = yoneda.map (e'.specialOver ≫ e.specialOver) ≫ σ
    rw [Functor.map_comp, Category.assoc]

end AlgebraicGeometry.Space
