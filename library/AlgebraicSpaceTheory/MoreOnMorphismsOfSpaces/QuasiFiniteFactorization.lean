/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiMainTheoremFiniteFactorization.lean,
ZariskiMainTheoremFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.EventualIsomorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteMorphismClosedImmersionLimit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenSubspaceOfClosedSubspace

/-!
# Factorizations of quasi-finite separated morphisms

## Main results

* `exists_isOpenImmersion_isFinite_comp_eq_of_isQuasiFinite`: a quasi-finite and separated morphism
  to a quasi-compact and quasi-separated algebraic space is a quasi-compact open immersion followed
  by a finite morphism.
* `exists_isOpenImmersion_isFinitePresentation_of_isQuasiFinite`: if the morphism is locally of
  finite presentation, then the finite morphism can be chosen of finite presentation.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 082K, 0874
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Filter

universe u

/-- Let the image of the monomorphism `j` be the subfunctor `V`.  Then `j` is an isomorphism onto
`V`. -/
theorem CategoryTheory.Subfunctor.isIso_lift_of_range_eq {C : Type*} [Category* C]
    {F G : C ⥤ Type u} {j : F ⟶ G} [Mono j] {V : Subfunctor G} (h : Subfunctor.range j = V) :
    IsIso (Subfunctor.lift j h.le) := by
  subst h
  exact inferInstanceAs (IsIso (Subfunctor.toRange j))

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The factorization over the normalization -/

/-- The stages of a presentation of an integral morphism to `Y` are quasi-separated if `Y` is. -/
private theorem IntegralFiniteSystem.isAbsolutelyQuasiSeparated_obj
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : T ⟶ Y} (P : IntegralFiniteSystem B S hS f)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) (i : P.indexType) :
    letI := P.indexPreorder
    IsAbsolutelyQuasiSeparated B S hS (P.diagram.obj (op i)) :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS
    (P.stageAlgebraicSpace (op i)) hYqs (P.stageFinitePresentation (op i)).2.2

/-- Let `g : T ⟶ Y` be an integral morphism to a quasi-compact and quasi-separated algebraic space
and `j : X ⟶ T` an open immersion with `X` quasi-compact and `X ⟶ Y` locally of finite type.  There
are an immersion `q` of `X` into an algebraic space `T'` and a finite morphism `T' ⟶ Y` with
composition `X ⟶ Y`. -/
private theorem exists_isImmersion_isFinite_comp_eq
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {g : T ⟶ Y} {j : X ⟶ T}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hT : IsAlgebraicSpace B S hS T) (hg : IsIntegralHom B S hS g) (hj : IsOpenImmersion B S hS j)
    (hXqc : IsQuasiCompactSpace B S hS X) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hft : IsLocallyOfFiniteType B S hS (j ≫ g)) :
    ∃ (T' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (q : X ⟶ T') (π : T' ⟶ Y),
      IsAlgebraicSpace B S hS T' ∧ IsAbsolutelyQuasiSeparated B S hS T' ∧
        IsImmersion B S hS q ∧ IsFinite B S hS π ∧ q ≫ π = j ≫ g := by
  let P := integralFiniteSystemOfIsIntegralHom B S hS g hT hY hg hYqc hYqs
  let := P.indexPreorder
  have := P.indexNonempty
  have := P.indexDirected
  have hP ⦃i k : P.indexType⦄ (h : i ≤ k) :
      IsAffineHom B S hS (P.diagram.map (homOfLE h).op) := by
    have hfin : IsFinite B S hS (P.diagram.map (homOfLE h).op ≫ P.structureMap.app (op i)) := by
      rw [P.structureMap.naturality (homOfLE h).op]
      simpa using P.stageFinite (op k)
    exact IsFinite.isAffineHom (isFinite_of_comp_of_isSeparated B S hS _ _ hfin
      (isSeparated_of_isFinite B S hS _ (P.stageAlgebraicSpace (op i)) hY (P.stageFinite (op i))))
  obtain ⟨i, hi⟩ := (eventually_isImmersion_comp_limitπ B S hS Y hY P.diagram
    (fun i ↦ P.stageAlgebraicSpace (op i)) P.structureMap (Cone.mk T P.limitCone) P.isLimit g
    (NatTrans.ext (funext fun i ↦ (P.compatible i).symm)) X hX hXqc j hP
    (P.isAbsolutelyQuasiSeparated_obj hYqs) hft (isImmersion_of_isOpenImmersion B S hS hj)).exists
  exact ⟨_, _, P.structureMap.app (op i), P.stageAlgebraicSpace (op i),
    P.isAbsolutelyQuasiSeparated_obj hYqs i, hi, P.stageFinite (op i),
    (Category.assoc _ _ _).trans (congrArg (j ≫ ·) (P.compatible (op i)).symm)⟩

/-- Let `f : X ⟶ Y` be a quasi-finite and separated morphism to a quasi-compact and quasi-separated
algebraic space.  Then `f` is a quasi-compact open immersion followed by a finite morphism. -/
@[stacks 082K]
theorem exists_isOpenImmersion_isFinite_comp_eq_of_isQuasiFinite
    (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f)
    (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) :
    ∃ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (j : X ⟶ T) (π : T ⟶ Y),
      IsAlgebraicSpace B S hS T ∧ IsOpenImmersion B S hS j ∧ IsQuasiCompact B S hS j ∧
        IsFinite B S hS π ∧ j ≫ π = f := by
  have hXqc := isQuasiCompactSpace_source_of_isQuasiCompact B S hS hY hYqc hqf.2
  obtain ⟨-, N, hfac, hopen, -, hint⟩ := zariskiMainTheorem B S hS f hX hY hqf hsep
  obtain ⟨T', q, π, hT', hT'qs, hq, hπ, hqπ⟩ := exists_isImmersion_isFinite_comp_eq hX hY
    N.isAlgebraicSpace hint hopen hXqc hYqc hYqs
    (hfac.symm ▸ fun U V a b h ha hb hcomm ↦ (hqf.1 U V a b h ha hb hcomm).1)
  obtain ⟨T, j, i, hT, hj, hi, hji⟩ :=
    exists_isOpenImmersion_isClosedImmersion_comp_eq_of_isQuasiCompact B S hS hT' q hq
      (isQuasiCompact_of_isQuasiCompactSpace B S hS hT' hT'qs hXqc q)
  have hiπ := isFinite_comp B S hS (isFinite_of_isClosedImmersion B S hS i hi) hπ
  have hTqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hT hYqs
    (isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isFinite B S hS _ hT hY hiπ))
  exact ⟨T, j, i ≫ π, hT, hj, isQuasiCompact_of_isQuasiCompactSpace B S hS hT hTqs hXqc j, hiπ,
    by rw [← Category.assoc, hji, hqπ, hfac]⟩

/-! ### Finite presentation -/

/-- The projections out of a cofiltered limit of monomorphisms are monomorphisms. -/
private theorem mono_π_of_mono_map {J : Type*} [Category* J] [IsCofiltered J] {C : Type*}
    [Category* C] {D : J ⥤ C} {c : Cone D} (hc : IsLimit c)
    (h : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (D.map f)) (i : J) : Mono (c.π.app i) := by
  refine ⟨fun a b hab ↦ hc.hom_ext fun j ↦ ?_⟩
  have := h (IsCofiltered.minToLeft i j)
  have hk : a ≫ c.π.app (IsCofiltered.min i j) = b ≫ c.π.app (IsCofiltered.min i j) :=
    (cancel_mono (D.map (IsCofiltered.minToLeft i j))).1 (by simpa using hab)
  rw [← c.w (IsCofiltered.minToRight i j), reassoc_of% hk]

/-- If the transition morphisms of a presentation of a finite morphism `T ⟶ Y` are closed
immersions, then so are the morphisms from `T` to the stages. -/
private theorem IntegralFiniteSystem.isClosedImmersion_limitCone_app
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : T ⟶ Y} (P : IntegralFiniteSystem B S hS f)
    (hcl : letI := P.indexPreorder
      ∀ (i j : P.indexType) (h : i ≤ j), IsClosedImmersion B S hS (P.diagram.map (homOfLE h).op))
    (hT : IsAlgebraicSpace B S hS T) (hY : IsAlgebraicSpace B S hS Y) (hf : IsFinite B S hS f)
    (i : P.indexTypeᵒᵖ) :
    letI := P.indexPreorder
    IsClosedImmersion B S hS (P.limitCone.app i) := by
  let := P.indexPreorder
  have := P.indexNonempty
  have := P.indexDirected
  have : Mono (P.limitCone.app i) := mono_π_of_mono_map P.isLimit
    (fun _ _ g ↦ mono_of_isClosedImmersion B S hS _ (hcl _ _ (leOfHom g.unop))) i
  have hfin : IsFinite B S hS (P.limitCone.app i) :=
    isFinite_of_comp_of_isSeparated B S hS _ _ (P.compatible i ▸ hf)
      (isSeparated_of_isFinite B S hS _ (P.stageAlgebraicSpace i) hY (P.stageFinite i))
  have hr := ((isFinite_iff_representable B S hS _ hT (P.stageAlgebraicSpace i)).mp hfin).2
  refine isClosedImmersion_of_mono_of_charts B S hS _ inferInstance ?_ ?_ <;>
    exact MorphismProperty.relative_monotone (F := yoneda)
      (fun _ _ g (_ : _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map g)) ↦
        by dsimp only [MorphismProperty.inverseImage]; infer_instance) _ hr

/-- The elements above `i₀` of a directed set are directed and cofinal. -/
private theorem isDirected_and_final_subtype_le {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (i₀ : I) : IsDirected {k : I // i₀ ≤ k} (· ≤ ·) ∧
      (Subtype.mono_coe fun k : I ↦ i₀ ≤ k).functor.Final := by
  have : IsDirected {k : I // i₀ ≤ k} (· ≤ ·) := ⟨fun a b ↦
    let ⟨m, ha, hb⟩ := exists_ge_ge a.1 b.1; ⟨⟨m, a.2.trans ha⟩, ha, hb⟩⟩
  have : Nonempty {k : I // i₀ ≤ k} := ⟨⟨i₀, le_rfl⟩⟩
  exact ⟨‹_›, (Monotone.final_functor_iff (Subtype.mono_coe fun k : I ↦ i₀ ≤ k)).2 fun k ↦
    let ⟨m, h₀, hk⟩ := exists_ge_ge i₀ k; ⟨⟨m, h₀⟩, hk⟩⟩

/-- The morphism to `Y` from the inverse images of `U` in a diagram over `Y`. -/
private def preimageDiagramToConst {J : Type u} [Category.{u} J]
    {F : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (τ : F ⟶ (Functor.const J).obj Z) (U : Subfunctor Z) (t : F ⟶ (Functor.const J).obj Y) :
    Subfunctor.preimageDiagram τ U ⟶ (Functor.const J).obj Y where
  app k := (U.preimage (τ.app k)).ι ≫ t.app k
  naturality j k φ := by
    have h := t.naturality φ
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h ⊢
    rw [← h]
    exact (Subfunctor.isPullback_preimageDiagram_map τ U φ).w_assoc _

/-- Let `T = lim Tᵢ` be a directed limit, along closed immersions, of algebraic spaces locally of
finite type over `Y`.  Let `U` be a quasi-compact open subspace of a stage and `X` isomorphic to the
inverse image of `U` in `T`.  If `X` is locally of finite presentation over `Y`, then `X` is
isomorphic to an open subspace of a stage. -/
private theorem exists_isIso_isOpenSubspace_of_isLimit {I : Type u} [Preorder I]
    [IsDirected I (· ≤ ·)] {D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {c : Cone D} (hc : IsLimit c)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i)) (t : D ⟶ (Functor.const _).obj Y)
    (hft : ∀ i, IsLocallyOfFiniteType B S hS (t.app i))
    (hcl : ∀ (i j : I) (h : i ≤ j), IsClosedImmersion B S hS (D.map (homOfLE h).op))
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {i₀ : I}
    {U : Subfunctor (D.obj (op i₀))} (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (g : X ⟶ (U.preimage (c.π.app (op i₀))).toFunctor) [hg : IsIso g] {s : c.pt ⟶ Y}
    (hs : ∀ i, c.π.app i ≫ t.app i = s)
    (hfp : IsLocallyOfFinitePresentation B S hS (g ≫ (U.preimage (c.π.app (op i₀))).ι ≫ s)) :
    ∃ (k : I) (V : Subfunctor (D.obj (op k))) (e : X ⟶ V.toFunctor), IsIso e ∧
      IsOpenSubspace B S hS V ∧
        e ≫ V.ι = g ≫ (U.preimage (c.π.app (op i₀))).ι ≫ c.π.app (op k) := by
  let J := {k : I // i₀ ≤ k}
  have : Nonempty J := ⟨⟨i₀, le_rfl⟩⟩
  let ι : J ⥤ I := (Subtype.mono_coe fun k : I ↦ i₀ ≤ k).functor
  obtain ⟨_, _⟩ := isDirected_and_final_subtype_le i₀
  let τ : ι.op ⋙ D ⟶ (Functor.const Jᵒᵖ).obj (D.obj (op i₀)) :=
    { app k := D.map (homOfLE k.unop.2).op
      naturality _ _ _ := (D.map_comp _ _).symm.trans (Category.comp_id _).symm }
  have hσ (k) : (c.whisker ι.op).π.app k ≫ τ.app k = c.π.app (op i₀) := c.w _
  have hV (k) : IsOpenSubspace B S hS (U.preimage (τ.app k)) :=
    isOpenSubspace_preimage B S hS _ U (hD _) (hD _) hU
  let t' := preimageDiagramToConst τ U (Functor.whiskerLeft ι.op t)
  obtain ⟨k, hk⟩ := (eventually_isIso_comp_limitπ B S hS Y hY (Subfunctor.preimageDiagram τ U)
    (fun k ↦ (hV (op k)).1) t' (Subfunctor.preimageCone τ U hσ)
    (Subfunctor.isLimitPreimageCone τ U hσ ((Functor.Initial.isLimitWhiskerEquiv ι.op c).symm hc))
    ((U.preimage (c.π.app (op i₀))).ι ≫ s)
    (NatTrans.ext (funext fun k ↦
      (Subfunctor.lift_ι_assoc _ (Subfunctor.range_le_preimage_cone τ U hσ k) _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hs (ι.op.obj k)))))) X hX g hg
    (fun k ↦ isQuasiCompactSpace_of_isClosedImmersion B S hS hUqc (U.fromPreimage (τ.app (op k)))
      ((isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
        (Subfunctor.isPullback_preimage _ U).flip (hcl _ _ k.2)))
    (fun k ↦ isLocallyOfFiniteType_comp B S hS (hV (op k)).1 (hD _) hY _ _
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
        (isLocallyOfFinitePresentation_of_isOpenImmersion B S hS (hV (op k)).2)) (hft _))
    (fun _ _ h ↦ (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (Subfunctor.isPullback_preimageDiagram_map τ U (homOfLE h).op).flip (hcl _ _ h)) hfp).exists
  exact ⟨k.1, _, _, hk, hV (op k), (Category.assoc _ _ _).trans
    (congrArg (g ≫ ·) (Subfunctor.lift_ι _ (Subfunctor.range_le_preimage_cone τ U hσ (op k))))⟩

/-- Let `f : X ⟶ Y` be a quasi-finite and separated morphism locally of finite presentation to a
quasi-compact and quasi-separated algebraic space.  Then `f` is a quasi-compact open immersion
followed by a finite morphism of finite presentation. -/
@[stacks 0874]
theorem exists_isOpenImmersion_isFinitePresentation_of_isQuasiFinite
    (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f)
    (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hfp : IsLocallyOfFinitePresentation B S hS f) :
    ∃ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (j : X ⟶ T) (π : T ⟶ Y),
      IsAlgebraicSpace B S hS T ∧ IsOpenImmersion B S hS j ∧ IsQuasiCompact B S hS j ∧
        IsFinite B S hS π ∧ IsFinitePresentation B S hS π ∧ j ≫ π = f := by
  have hXqc := isQuasiCompactSpace_source_of_isQuasiCompact B S hS hY hYqc hqf.2
  obtain ⟨T, j, π, hT, hj, -, hπ, rfl⟩ :=
    exists_isOpenImmersion_isFinite_comp_eq_of_isQuasiFinite f hX hY hqf hsep hYqc hYqs
  obtain ⟨P, hcl⟩ :=
    exists_integralFiniteSystem_isClosedImmersion_of_isFinite π hT hY hπ hYqc hYqs
  let := P.indexPreorder
  have := P.indexNonempty
  have := P.indexDirected
  let i₀ : P.indexType := Classical.arbitrary _
  obtain ⟨U, hU, hUqc, hUj⟩ := exists_isOpenSubspace_preimage_eq_range B S hS hX
    (P.stageAlgebraicSpace (op i₀)) hj (P.isClosedImmersion_limitCone_app hcl hT hY hπ (op i₀)) hXqc
  have := mono_of_isOpenImmersion B S hS j hj
  have := Subfunctor.isIso_lift_of_range_eq hUj.symm
  obtain ⟨k, V, e, he, hV, heV⟩ := exists_isIso_isOpenSubspace_of_isLimit P.isLimit
    P.stageAlgebraicSpace P.structureMap (fun i ↦
      isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS (P.stageFinitePresentation i).1)
    hcl hX hY hU hUqc (Subfunctor.lift j hUj.symm.le) (fun i ↦ (P.compatible i).symm)
    (by rwa [Subfunctor.lift_ι_assoc])
  rw [Subfunctor.lift_ι_assoc] at heV
  refine ⟨P.diagram.obj (op k), j ≫ P.limitCone.app (op k), P.structureMap.app (op k),
    P.stageAlgebraicSpace _, heV ▸ isOpenImmersion_comp B S hS _ _
      (isOpenImmersion_of_isIso B S hS _) hV.2, isQuasiCompact_of_isQuasiCompactSpace B S hS
        (P.stageAlgebraicSpace _) (P.isAbsolutelyQuasiSeparated_obj hYqs k)
        hXqc _,
    P.stageFinite _, P.stageFinitePresentation _, ?_⟩
  rw [Category.assoc, ← P.compatible]

end AlgebraicGeometry.Space
