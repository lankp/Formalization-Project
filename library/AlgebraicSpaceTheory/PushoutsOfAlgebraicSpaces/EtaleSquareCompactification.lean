/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/EtaleSquareCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.NoetherianOverIntegers
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenImmersionAfterBlowup
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.GluedCompactification
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.GluedValuativeStep
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.SeparatedPushoutAlongChart

/-!
# Compactifications glue across an elementary distinguished square

Let `Y` be a quasi-compact and quasi-separated algebraic space of finite type over `Spec ℤ`, let `U`
be separated and of finite type over `Y`, and let `(U₂ ⊆ U, f : U₁ ⟶ U)` be an elementary
distinguished square.  If `U₁` and `U₂` have compactifications over `Y`, so does `U`.

## Main results

* `AlgebraicGeometry.Space.HasCompactification.exists_isSchemeTheoreticallyDense`: a
  compactification may be taken with dense image
* `AlgebraicGeometry.Space.denseRange_of_isAdmissibleBlowup`: density survives an admissible blowup
  and restriction to an open subspace
* `AlgebraicGeometry.Space.hasCompactification_of_isElementaryDistinguishedSquare`:
  compactifications glue

## References

* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
* [Stacks Project, Tag 088G](https://stacks.math.columbia.edu/tag/088G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- If `f : U ⟶ Y` has a compactification, then it has one in which `U` is scheme-theoretically
dense. -/
theorem HasCompactification.exists_isSchemeTheoreticallyDense
    {U Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hY : IsAlgebraicSpace B S hS Y) {f : U ⟶ Y}
    (hf : HasCompactification B S hS f) :
    ∃ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (j : U ⟶ X) (p : X ⟶ Y),
      IsAlgebraicSpace B S hS X ∧ IsOpenImmersion B S hS j ∧ IsQuasiCompact B S hS j ∧
        IsProper B S hS p ∧ j ≫ p = f ∧
        IsSchemeTheoreticallyDense B S hS (Subfunctor.range j) := by
  obtain ⟨X, j, p, hX, hj, hjqc, hp, rfl⟩ := hf
  obtain ⟨hopen, -, -, hdense, -⟩ :=
    isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced B S hS hU hX j
      (isImmersion_of_isOpenImmersion B S hS hj) (Or.inl hjqc)
  have hIc := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS j hX
  have : Mono (schemeTheoreticImageSubfunctor B S hS j).ι :=
    mono_of_isClosedImmersion B S hS _ hIc.2
  refine ⟨_, toSchemeTheoreticImage B S hS j, (schemeTheoreticImageSubfunctor B S hS j).ι ≫ p,
    hIc.1, hopen, IsQuasiCompact.of_comp_mono B S hS _ _ (by rwa [toSchemeTheoreticImage_ι]),
    isProper_comp B S hS hIc.1 hX hY _ _
      (isProper_of_isClosedImmersion B S hS hIc.1 hX _ hIc.2) hp,
    by rw [← Category.assoc, toSchemeTheoreticImage_ι], hdense⟩

/-- Let `j : U ⟶ X` be an open immersion with scheme-theoretically dense image, `b : X' ⟶ X` a
`U`-admissible blowup, and `e : U ⟶ V'` a morphism into an open subspace of `X'` with image
`b⁻¹(U)`.  Then `e` has dense image. -/
theorem denseRange_of_isAdmissibleBlowup {U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U) {X X' : AlgebraicSpaces B S hS} {j : U ⟶ X.1}
    (hj : IsOpenImmersion B S hS j)
    (hd : IsSchemeTheoreticallyDense B S hS (Subfunctor.range j)) {b : X' ⟶ X}
    (hb : IsAdmissibleBlowup B S hS
      ⟨Subfunctor.range j, isOpenSubspace_subfunctorRange B S hS hU hj⟩ b)
    (V' : OpenSubspaces B S hS X'.1) (e : U ⟶ V'.1.toFunctor)
    (he : Subfunctor.range (e ≫ V'.1.ι) = (Subfunctor.range j).preimage b.hom)
    (heb : e ≫ V'.1.ι ≫ b.hom = j) :
    DenseRange (pointsMap B S hS U e) := by
  obtain ⟨Zc, -, -, hbl⟩ := hb
  have hd' := dense_subspacePointSet_of_isSchemeTheoreticallyDense B S hS _
    (isSchemeTheoreticallyDense_preimage_of_isBlowupAlong_of_isSchemeTheoreticallyDense b Zc hbl _
      hd)
  have : Mono j := mono_of_presheaf_isOpenImmersion hj
  have : Mono (e ≫ V'.1.ι) :=
    mono_of_mono_fac (show (e ≫ V'.1.ι) ≫ b.hom = j by rw [Category.assoc, heb])
  rw [← he, subspacePointSet_range, pointsMap_comp, Set.range_comp] at hd'
  have hemb : IsOpenEmbedding (pointsMap B S hS _ V'.1.ι) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_pointsMap B S hS _)
      (pointsMap_injective_of_mono B S hS V'.1.ι)
      (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ V'.2.2)
  have := hd'.preimage hemb.isOpenMap
  rwa [Set.preimage_image_eq _ hemb.injective] at this

/-- The inclusion of an open subspace of a Noetherian algebraic space is of finite type. -/
theorem isFiniteType_ι_of_isNoetherian
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hN : IsNoetherian B S hS X) {O : Subfunctor X} (hO : IsOpenSubspace B S hS O) :
    IsFiniteType B S hS O.ι :=
  ⟨isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
    (isLocallyOfFinitePresentation_of_isEtale B S hS (isEtale_ι_of_isOpenSubspace hO)),
    isQuasiCompact_ι_of_isNoetherian B S hS hX hN hO⟩

/-- Let `U ⊆ W` and `h : N ⟶ W` form an elementary distinguished square over `Y`.  If `U` is of
finite type over `Y` and `N` is an open subspace of a Noetherian `X` of finite type over `Y`, then
`W` is of finite type over `Y`. -/
theorem isFiniteType_of_isElementaryDistinguishedSquare_of_isNoetherian
    {Y W X : AlgebraicSpaces B S hS}
    {U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    {Uw : Subfunctor W.1} (ε : U ≅ Uw.toFunctor) {O : Subfunctor X.1} (hO : IsOpenSubspace B S hS O)
    (hXN : IsNoetherian B S hS X.1) {h : O.toFunctor ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uw h) {g : W.1 ⟶ Y.1} {π : X.1 ⟶ Y.1}
    (hπ : IsFiniteType B S hS π) {p : U ⟶ Y.1} (hp : IsFiniteType B S hS p)
    (hgU : ε.hom ≫ Uw.ι ≫ g = p) (hgN : h ≫ g = O.ι ≫ π) :
    IsFiniteType B S hS g := by
  refine isFiniteType_of_isElementaryDistinguishedSquare (V := ⟨O.toFunctor, hO.1⟩)
    (f := ObjectProperty.homMk h) hsq (ObjectProperty.homMk g) hYqc hYqs ?_ ?_
  · have : Uw.ι ≫ g = inv ε.hom ≫ p := by rw [← hgU, IsIso.inv_hom_id_assoc]
    change IsFiniteType B S hS (Uw.ι ≫ g)
    rw [this]
    exact isFiniteType_comp' B S hS _ _ hU Y.2 (isProper_of_isIso B S hS _).2.1 hp
  · change IsFiniteType B S hS (h ≫ g)
    rw [hgN]
    exact isFiniteType_comp' B S hS _ _ X.2 Y.2 (isFiniteType_ι_of_isNoetherian X.2 hXN hO) hπ

/-- Let `W₁` and `W₂` be separated over `Y`, glued from `U` and an open subspace `Oᵢ` of a proper
`Xᵢ` over `Y`.  If every morphism from the fraction field of a valuation ring to `U` over `Y`
extends to `W₁` or to `W₂` after a dominating extension, then `U` has a compactification over `Y`.
-/
private theorem hasCompactification_of_isElementaryDistinguishedSquare_of_isProper
    {Y U X₁ X₂ W₁ W₂ : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (hYN : IsNoetherian B S hS Y.1) {p : U.1 ⟶ Y.1} (hpft : IsFiniteType B S hS p)
    {O₁ : Subfunctor X₁.1} (hO₁ : IsOpenSubspace B S hS O₁) {π₁ : X₁.1 ⟶ Y.1}
    (hπ₁ : IsProper B S hS π₁) {Uw₁ : Subfunctor W₁.1} (ε₁ : U.1 ≅ Uw₁.toFunctor)
    {h₁ : O₁.toFunctor ⟶ W₁.1} (hsq₁ : IsElementaryDistinguishedSquare B S hS W₁.2 Uw₁ h₁)
    {g₁ : W₁.1 ⟶ Y.1} (hgU₁ : ε₁.hom ≫ Uw₁.ι ≫ g₁ = p) (hgN₁ : h₁ ≫ g₁ = O₁.ι ≫ π₁)
    (hg₁ : IsSeparated B S hS g₁)
    {O₂ : Subfunctor X₂.1} (hO₂ : IsOpenSubspace B S hS O₂) {π₂ : X₂.1 ⟶ Y.1}
    (hπ₂ : IsProper B S hS π₂) {Uw₂ : Subfunctor W₂.1} (ε₂ : U.1 ≅ Uw₂.toFunctor)
    {h₂ : O₂.toFunctor ⟶ W₂.1} (hsq₂ : IsElementaryDistinguishedSquare B S hS W₂.2 Uw₂ h₂)
    {g₂ : W₂.1 ⟶ Y.1} (hgU₂ : ε₂.hom ≫ Uw₂.ι ≫ g₂ = p) (hgN₂ : h₂ ≫ g₂ = O₂.ι ≫ π₂)
    (hg₂ : IsSeparated B S hS g₂)
    (hval : ∀ {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
      (γ : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U.1)
      (σ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ Y.1),
      γ ≫ p = yoneda.map q.fracHom ≫ σ →
      ∃ e : q.DominatingExtension,
        (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₁.1,
          yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ ε₁.hom ≫ Uw₁.ι ∧
            h ≫ g₁ = yoneda.map e.specialOver ≫ σ) ∨
        (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₂.1,
          yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ ε₂.hom ≫ Uw₂.ι ∧
            h ≫ g₂ = yoneda.map e.specialOver ≫ σ)) :
    HasCompactification B S hS p := by
  have hg₁ft : IsFiniteType B S hS g₁ :=
    isFiniteType_of_isElementaryDistinguishedSquare_of_isNoetherian U.2 hYqc hYqs ε₁ hO₁
      (isNoetherian_of_isProper X₁.2 Y.2 hYN _ hπ₁) hsq₁ hπ₁.isFiniteType hpft hgU₁ hgN₁
  have hg₂ft : IsFiniteType B S hS g₂ :=
    isFiniteType_of_isElementaryDistinguishedSquare_of_isNoetherian U.2 hYqc hYqs ε₂ hO₂
      (isNoetherian_of_isProper X₂.2 Y.2 hYN _ hπ₂) hsq₂ hπ₂.isFiniteType hpft hgU₂ hgN₂
  have ha₁ : IsOpenImmersion B S hS (ε₁.hom ≫ Uw₁.ι) :=
    isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _) hsq₁.isOpenSubspace.2
  have ha₂ : IsOpenImmersion B S hS (ε₂.hom ≫ Uw₂.ι) :=
    isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _) hsq₂.isOpenSubspace.2
  exact hasCompactification_of_forall_exists_lift hYqc hYqs hpft
    (ObjectProperty.homMk (ε₁.hom ≫ Uw₁.ι)) (ObjectProperty.homMk (ε₂.hom ≫ Uw₂.ι)) ha₁ ha₂
    (ObjectProperty.homMk g₁) (ObjectProperty.homMk g₂) hg₁ hg₁ft hg₂ hg₂ft
    (by simpa only [ObjectProperty.homMk_hom, Category.assoc] using hgU₁)
    (by simpa only [ObjectProperty.homMk_hom, Category.assoc] using hgU₂) hval

/-- A proper morphism satisfies the existence part of the valuative criterion. -/
private theorem existence_of_isProper {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {π : X ⟶ Y}
    (hπ : IsProper B S hS π) : ValuativeCriterion.Existence π :=
  valuativeCriterion_existence_of_isQuasiSeparated_of_universallyClosed hX hY π
    (isQuasiSeparated_of_isSeparated B S hS hπ.1) hπ.2.2

/-- Let `ψ : V ⟶ U` be separated and `e : U₂ ⟶ V` a dense morphism over the open subspace `U₂ ⊆ U`.
Then every point of `V` off `U₂` lies over the complement of `U₂`. -/
private theorem compl_range_subset_preimage_of_denseRange {U V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U) (hV : IsAlgebraicSpace B S hS V) {U₂ : Subfunctor U}
    (hU₂ : IsOpenSubspace B S hS U₂) {ψ : V ⟶ U} (hψ : IsSeparated B S hS ψ)
    {e : U₂.toFunctor ⟶ V} (heψ : e ≫ ψ = U₂.ι) (hd : DenseRange (pointsMap B S hS _ e)) :
    (Set.range (pointsMap B S hS _ e))ᶜ ⊆
      pointsMap B S hS V ψ ⁻¹' (Set.range (pointsMap B S hS _ U₂.ι))ᶜ := by
  intro x hx hψx
  refine hx (preimage_range_comp_subset_range_of_denseRange hU hV hU₂.1 hψ
    (by rw [heψ]; exact hU₂.2) hd ?_)
  rw [Set.mem_preimage, heψ]
  exact hψx

/-- Let `Y` be quasi-compact, quasi-separated and Noetherian, `p : U ⟶ Y` separated and of finite
type, and `U₂ ⊆ U` open with complement `Z`.  Let there be given

* a proper `π₁ : X₁ ⟶ Y`, an open immersion `ι₁ : V₁ ⟶ X₁`, a proper `ψ₁ : V₁ ⟶ U` over `Y`, an open
  immersion `j : U₁ ⟶ V₁` such that `f = j ≫ ψ₁` is étale and an isomorphism over `Z`, an open `N ⊆
  |X₁|` which meets `V₁` only in `U₁` and contains the closure of `f⁻¹ Z`, and a separated `W₁`
  glued from `U` and `N` along `U₁`;
* a proper `π₂ : X₂ ⟶ Y`, an open immersion `ι₂ : V₂ ⟶ X₂`, a proper `ψ₂ : V₂ ⟶ U` over `Y`, and a
  dense open immersion `e₂ : U₂ ⟶ V₂` over `U`.

Then `U` has a compactification over `Y`. -/
theorem hasCompactification_of_isProper_extensions
    {Y : AlgebraicSpaces B S hS} (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) (hYN : IsNoetherian B S hS Y.1)
    {U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U) {p : U ⟶ Y.1}
    (hpsep : IsSeparated B S hS p) (hpft : IsFiniteType B S hS p) (U₂ : Subfunctor U)
    (hU₂ : IsOpenSubspace B S hS U₂) (hZs : IsClosed (Set.range (pointsMap B S hS _ U₂.ι))ᶜ)
    {X₁ : AlgebraicSpaces B S hS} {π₁ : X₁.1 ⟶ Y.1} (hπ₁ : IsProper B S hS π₁)
    {V₁ U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV₁ : IsAlgebraicSpace B S hS V₁)
    (hU₁ : IsAlgebraicSpace B S hS U₁) {ψ₁ : V₁ ⟶ U} (hψ₁ : IsProper B S hS ψ₁)
    {ι₁ : V₁ ⟶ X₁.1} (hι₁ : IsOpenImmersion B S hS ι₁) (h₁ : ψ₁ ≫ p = ι₁ ≫ π₁)
    {j : U₁ ⟶ V₁} (hj : IsOpenImmersion B S hS j) (hf : IsEtale B S hS (j ≫ ψ₁))
    (hiso : IsIso ((reducedClosedSubspace B S hS U hU _ hZs).fromPreimage (j ≫ ψ₁)))
    (Nset : Set (points B S hS X₁.1)) (hNo : IsOpen Nset)
    (hN₂ : Nset ∩ Set.range (pointsMap B S hS V₁ ι₁) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι₁)))
    (hN₃ : closure (pointsMap B S hS U₁ (j ≫ ι₁) ''
      (pointsMap B S hS U₁ (j ≫ ψ₁) ⁻¹' (Set.range (pointsMap B S hS _ U₂.ι))ᶜ)) ⊆ Nset)
    {jN : U₁ ⟶ (openSubspaceOfPoints B S hS X₁.1 Nset).toFunctor}
    (hjN : jN ≫ (openSubspaceOfPoints B S hS X₁.1 Nset).ι = j ≫ ι₁)
    {W₁ : AlgebraicSpaces B S hS} {Uw₁ : Subfunctor W₁.1} {ε₁ : U ≅ Uw₁.toFunctor}
    {fW₁ : (openSubspaceOfPoints B S hS X₁.1 Nset).toFunctor ⟶ W₁.1} {g₁ : W₁.1 ⟶ Y.1}
    (hsq₁ : IsElementaryDistinguishedSquare B S hS W₁.2 Uw₁ fW₁)
    (hpb₁ : IsPullback jN (j ≫ ψ₁) fW₁ (ε₁.hom ≫ Uw₁.ι)) (hgU₁ : ε₁.hom ≫ Uw₁.ι ≫ g₁ = p)
    (hgN₁ : fW₁ ≫ g₁ = (openSubspaceOfPoints B S hS X₁.1 Nset).ι ≫ π₁)
    (hg₁ : IsSeparated B S hS g₁)
    {X₂ : AlgebraicSpaces B S hS} {π₂ : X₂.1 ⟶ Y.1} (hπ₂ : IsProper B S hS π₂)
    {V₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV₂ : IsAlgebraicSpace B S hS V₂) {ψ₂ : V₂ ⟶ U}
    (hψ₂ : IsProper B S hS ψ₂) {ι₂ : V₂ ⟶ X₂.1} (hι₂ : IsOpenImmersion B S hS ι₂)
    (h₂ : ψ₂ ≫ p = ι₂ ≫ π₂) {e₂ : U₂.toFunctor ⟶ V₂} (he₂ : IsOpenImmersion B S hS e₂)
    (he₂ψ : e₂ ≫ ψ₂ = U₂.ι) (hd : DenseRange (pointsMap B S hS _ e₂)) :
    HasCompactification B S hS p := by
  have hV₂qc := isQuasiCompactSpace_source_of_isQuasiCompact B S hS hU
    (isQuasiCompactSpace_source_of_isQuasiCompact B S hS Y.2 hYqc hpft.2) hψ₂.isFiniteType.2
  obtain ⟨X₂', b, ι₂', E, t, r, hE, hb, hι₂'b, hι₂'o, ht, hr, hrN, hcl, hfac⟩ :=
    exists_isFlat_cover_closure_of_isEtale hYqc hYqs hU hV₁ hV₂ hU₁ hψ₁ hψ₂ hpsep hpft.2 hπ₁
      hπ₂ hι₁ hι₂ h₁ h₂ hV₂qc hj hf _ hZs hiso Nset hNo hN₃
  set π₂' : X₂' ⟶ Y := b ≫ ObjectProperty.homMk π₂ with hπ₂'def
  have hπ₂'P : IsProper B S hS π₂'.hom := isProper_comp B S hS X₂'.2 X₂.2 Y.2 _ _ hb hπ₂
  have h₂' : ψ₂ ≫ p = ι₂' ≫ π₂'.hom := by
    rw [h₂, ← hι₂'b]
    simp only [Category.assoc, hπ₂'def, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom]
  obtain ⟨jN₂, W₂, Uw₂, ε₂, fW₂, g₂, hjN₂, hsq₂, hpb₂, hgU₂, hgN₂, hg₂⟩ :=
    exists_isSeparated_pushout_of_isOpenImmersion (π := π₂') hπ₂'P.1 hV₂ hU hU₂.1 hψ₂ hpsep
      hι₂'o he₂ h₂' (by rw [he₂ψ]; exact hU₂.2)
  have hr' : r ≫ π₁ = t ≫ π₂'.hom := by
    rw [hr]
    simp only [hπ₂'def, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
  exact hasCompactification_of_isElementaryDistinguishedSquare_of_isProper (U := ⟨U, hU⟩) hYqc
    hYqs hYN hpft (isOpenSubspace_openSubspaceOfPoints B S hS X₁.2 Nset hNo) hπ₁ ε₁ hsq₁ hgU₁ hgN₁
    hg₁ (isOpenSubspace_openSubspaceOfPoints B S hS X₂'.2 _ isClosed_closure.isOpen_compl) hπ₂'P ε₂
    hsq₂ hgU₂ hgN₂ hg₂ fun q γ σ hγσ ↦
      ValuativeSquare.exists_lift_of_isElementaryDistinguishedSquare hU hU₂ X₁.2 X₂'.2 hV₁ hV₂ hU₁
        hE (existence_of_isProper X₁.2 Y.2 hπ₁) (existence_of_isProper X₂'.2 Y.2 hπ₂'P) hι₁ h₁ hj
        hι₂'o h₂' he₂ψ hZs hiso
        (compl_range_subset_preimage_of_denseRange hU hV₂ hU₂ hψ₂.1 he₂ψ hd) Nset hNo hN₂ hN₃ hjN
        hpb₁.w hgN₁ hjN₂ hpb₂.w hgN₂ (by simpa only [Category.assoc] using hgU₂) ht hr' hrN hcl
        hfac q γ σ hγσ

/-- Let `e : V ⟶ V'` be a morphism into an open subspace of `X'` which lies over an open immersion
`j : V ⟶ X` through `b : X' ⟶ X`.  If the image of `V` in `X'` is `b⁻¹(j(V))`, then `e` is an open
immersion. -/
theorem isOpenImmersion_of_range_eq_preimage {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : IsAlgebraicSpace B S hS V) {X X' : AlgebraicSpaces B S hS} {j : V ⟶ X.1}
    (hj : IsOpenImmersion B S hS j) {b : X' ⟶ X} (V' : OpenSubspaces B S hS X'.1)
    (e : V ⟶ V'.1.toFunctor)
    (he : Subfunctor.range (e ≫ V'.1.ι) = (Subfunctor.range j).preimage b.hom)
    (heb : e ≫ V'.1.ι ≫ b.hom = j) :
    IsOpenImmersion B S hS e := by
  have : Mono j := mono_of_presheaf_isOpenImmersion hj
  have : Mono (e ≫ V'.1.ι) :=
    mono_of_mono_fac (show (e ≫ V'.1.ι) ≫ b.hom = j by rw [Category.assoc, heb])
  have : Mono V'.1.ι := mono_of_presheaf_isOpenImmersion V'.2.2
  have hro : IsOpenSubspace B S hS (Subfunctor.range (e ≫ V'.1.ι)) := by
    rw [he]
    exact isOpenSubspace_preimage B S hS b.hom _ X.2 X'.2
      (isOpenSubspace_subfunctorRange B S hS hV hj)
  refine isOpenImmersion_of_comp_mono B S hS e V'.1.ι ?_
  rw [← Subfunctor.toRange_ι (e ≫ V'.1.ι)]
  exact isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _) hro.2

/-- Let `p : U ⟶ Y` be separated and of finite type and `U₂ ⊆ U` an open subspace with a
compactification over `Y`.  Then there are a proper `π : X ⟶ Y`, an open immersion `ι : V ⟶ X`, a
proper `ψ : V ⟶ U` over `Y`, and a dense open immersion `e : U₂ ⟶ V` over `U`. -/
private theorem exists_isProper_extension_of_isOpenSubspace
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    {U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U) {p : U ⟶ Y}
    (hpsep : IsSeparated B S hS p) (hpft : IsFiniteType B S hS p) {U₂ : Subfunctor U}
    (hU₂ : IsOpenSubspace B S hS U₂) (hc : HasCompactification B S hS (U₂.ι ≫ p)) :
    ∃ (X : AlgebraicSpaces B S hS) (π : X.1 ⟶ Y) (V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
      (ψ : V ⟶ U) (ι : V ⟶ X.1) (e : U₂.toFunctor ⟶ V),
      IsProper B S hS π ∧ IsAlgebraicSpace B S hS V ∧ IsProper B S hS ψ ∧
        IsOpenImmersion B S hS ι ∧ ψ ≫ p = ι ≫ π ∧ IsOpenImmersion B S hS e ∧ e ≫ ψ = U₂.ι ∧
        DenseRange (pointsMap B S hS _ e) := by
  obtain ⟨X₀, j, p₀, hX₀, hj, hjqc, hp₀, hjp, hd⟩ := hc.exists_isSchemeTheoreticallyDense hU₂.1 hY
  obtain ⟨X, b, hb, V, e, ψ, hVr, heb, hψ, heψ, hψp⟩ :=
    exists_isAdmissibleBlowup_isProper_extension (T := ⟨Y, hY⟩) (U := ⟨U, hU⟩)
      (V := ⟨U₂.toFunctor, hU₂.1⟩) (Y := ⟨X₀, hX₀⟩) hYqc hYqs p hpft hpsep U₂.ι j p₀ hj hjqc hp₀ hjp
  exact ⟨X, _, V.1.toFunctor, ψ, V.1.ι, e, isProper_comp B S hS X.2 hX₀ hY _ _ hb.isProper hp₀,
    V.2.1, hψ, V.2.2, hψp, isOpenImmersion_of_range_eq_preimage hU₂.1 hj V e hVr heb, heψ,
    denseRange_of_isAdmissibleBlowup hU₂.1 hj hd hb V e hVr heb⟩

/-- **Compactifications glue across an elementary distinguished square.**  Let `Y` be a
quasi-compact and quasi-separated algebraic space of finite type over `Spec ℤ`, let `p : U ⟶ Y` be
separated and of finite type, and let `(U₂ ⊆ U, f : U₁ ⟶ U)` be an elementary distinguished square.
If `U₁` and `U₂` have compactifications over `Y`, so does `U`.  The Stacks Project states this when
`U₁ ×_U U₂` is dense in `U`. -/
@[stacks 0F4B]
theorem hasCompactification_of_isElementaryDistinguishedSquare
    {U Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hYft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS Y)))
    {p : U ⟶ Y} (hpsep : IsSeparated B S hS p) (hpft : IsFiniteType B S hS p) {U₂ : Subfunctor U}
    {U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₁ : U₁ ⟶ U}
    (hsq : IsElementaryDistinguishedSquare B S hS hU U₂ f₁)
    (hc₁ : HasCompactification B S hS (f₁ ≫ p)) (hc₂ : HasCompactification B S hS (U₂.ι ≫ p)) :
    HasCompactification B S hS p := by
  have hYN : IsNoetherian B S hS Y :=
    isNoetherian_of_isFiniteType_viewOverIntegers B S hS _ hY hYqs hYft
  have hU₁ := hsq.isAlgebraicSpace
  have hf₁sep : IsSeparated B S hS f₁ := isSeparated_of_comp B S hS f₁ p hc₁.isSeparated
  obtain ⟨X₁₀, j₁, p₁, hX₁₀, hj₁, hj₁qc, hp₁, hjp₁⟩ := hc₁
  obtain ⟨X₁', b₁, hb₁, V₁, e₁, ψ₁, hV₁r, he₁b, hψ₁, he₁ψ, hψ₁p⟩ :=
    exists_isAdmissibleBlowup_isProper_extension (T := ⟨Y, hY⟩) (U := ⟨U, hU⟩)
      (V := ⟨U₁, hU₁⟩) (Y := ⟨X₁₀, hX₁₀⟩) hYqc hYqs p hpft hpsep f₁ j₁ p₁ hj₁ hj₁qc
      hp₁ hjp₁
  have he₁o : IsOpenImmersion B S hS e₁ :=
    isOpenImmersion_of_range_eq_preimage hU₁ hj₁ V₁ e₁ hV₁r he₁b
  have hπ₁ : IsProper B S hS (b₁.hom ≫ p₁) :=
    isProper_comp B S hS X₁'.2 hX₁₀ hY _ _ hb₁.isProper hp₁
  subst he₁ψ
  obtain ⟨X₁'', b', ι₁, Nset, hNo, jN, W₁, Uw₁, ε₁, fW₁, g₁, hb', hι₁b, hι₁o, -, hjN, hN₂, hN₃,
    hsq₁, hpb₁, hgU₁, hgN₁, hg₁⟩ :=
    exists_isSeparated_pushout_offDiagonal_chart (Y := ⟨Y, hY⟩)
      (π := ObjectProperty.homMk (b₁.hom ≫ p₁)) hπ₁ hYN V₁.2.1 hU hU₁ hψ₁ hpsep V₁.2.2 he₁o
      hψ₁p hsq.isEtale hf₁sep _ hsq.isClosedComplement hsq.isIsoOverComplement
  obtain ⟨X₂, π₂, V₂, ψ₂, ι₂, e₂, hπ₂, hV₂, hψ₂, hι₂, hψ₂p, he₂, he₂ψ, hd⟩ :=
    exists_isProper_extension_of_isOpenSubspace hY hYqc hYqs hU hpsep hpft hsq.isOpenSubspace hc₂
  exact hasCompactification_of_isProper_extensions (Y := ⟨Y, hY⟩) hYqc hYqs hYN hU hpsep hpft
    U₂ hsq.isOpenSubspace hsq.isClosedComplement
    (isProper_comp B S hS X₁''.2 X₁'.2 hY _ _ hb' hπ₁) V₁.2.1 hU₁ hψ₁ hι₁o
    (by rw [hψ₁p, ← hι₁b, Category.assoc]) he₁o hsq.isEtale
    hsq.isIsoOverComplement Nset hNo hN₂ hN₃ hjN hsq₁ hpb₁ hgU₁ hgN₁
    hg₁ hπ₂ hV₂ hψ₂ hι₂ hψ₂p he₂ he₂ψ hd

end AlgebraicGeometry.Space
