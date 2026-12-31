/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/
SeparatedDescentOfCutoffBoundedSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.CutoffBoundedSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescentBounded
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso

/-!
# Separatedness descends to a stage of a system bounded by the cutoff

Let `X = lim X_i` be a directed limit over a quasi-separated algebraic space `Y` of quasi-compact
and quasi-separated algebraic spaces with affine transition morphisms, and let the system be bounded
by the cutoff of the site. If `X ⟶ Y` is separated, then `X_i ⟶ Y` is separated for some `i`.

## Main results

* `Space.DescentSituation.exists_isSeparated_system_app_of_isCutoffBoundedSystem`: [Stacks Project,
  Tag 086X] for a system bounded by the cutoff. Let `Y` be a quasi-separated algebraic space over
  `S` and let `X = lim X_i` be a directed limit over `Y`, with affine transition morphisms, of
  quasi-compact and quasi-separated algebraic spaces. If `X ⟶ Y` is separated, then `X_i ⟶ Y` is
  separated for all sufficiently large `i`.
* `AlgebraicGeometry.Space.DescentSituation.exists_isSeparated_system_app_of_mono`: [Stacks Project,
  Tag 086X] for a system with monomorphic transition morphisms and fewer stages than the cutoff of
  the site: if `X ⟶ Y` is separated, then `X_i ⟶ Y` is separated for all sufficiently large `i`.

## References

* [Stacks Project, Tag 084T](https://stacks.math.columbia.edu/tag/084T)
* [Stacks Project, Tag 086X](https://stacks.math.columbia.edu/tag/086X)
* [Stacks Project, Tag 081B](https://stacks.math.columbia.edu/tag/081B)
* [Stacks Project, Tag 01ZP](https://stacks.math.columbia.edu/tag/01ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Descending a closed immersion into a product of charts -/

section ProductDiagrams

variable {K : Type u} [Category.{u} K] [IsCofiltered K] (hSaff : IsAffine S)
  (V : K ⥤ BigFppfOver B S hS)
  (hVaff : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))

include hSaff hVaff in
/-- Let `U` be the limit of a cofiltered system of fewer affine charts `U_k` than the cutoff, of
uniformly bounded size. A closed immersion into `U ×_S U` whose composite with the first projection
is locally of finite type is a closed immersion into `U ×_S U_k` for all sufficiently late `k`. -/
theorem exists_isClosedImmersion_comp_prodMap_π_of_size_le
    (hK : #K < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hVsize : ∀ j, ((BigFppfOver.toScheme B S hS).obj (V.obj j)).size ≤ μ)
    {c : Cone V} (hc : IsLimit c)
    (hcaff : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt))
    {R : Scheme.{u}} (g : R ⟶ (BigFppfOver.toScheme B S hS).obj (c.pt ⨯ c.pt))
    (hg : _root_.AlgebraicGeometry.IsClosedImmersion g) (k₀ : K)
    (hft : LocallyOfFiniteType (g ≫ (BigFppfOver.toScheme B S hS).map prod.fst)) :
    ∃ k₁ : K, ∀ (k : K) (_ : k ⟶ k₁),
      _root_.AlgebraicGeometry.IsClosedImmersion
        (g ≫ (BigFppfOver.toScheme B S hS).map (prod.map (𝟙 c.pt) (c.π.app k))) := by
  have : IsConnected K := IsCofiltered.isConnected K
  have := prod_preservesConnectedLimits (J := K) c.pt
  have hW (j : K) : IsAffine (((V ⋙ prod.functor.obj c.pt) ⋙ BigFppfOver.toScheme B S hS).obj j) :=
    isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ hcaff (hVaff j)
  have := BigFppfOver.preservesLimit_toScheme_of_size_le (V ⋙ prod.functor.obj c.pt) hW hK
    (max_lt c.pt.left.property hμ) fun j ↦
      (size_toScheme_obj_prod_le B S hS c.pt (V.obj j)).trans (max_le_max le_rfl (hVsize j))
  have hgft : LocallyOfFiniteType
      (g ≫ (BigFppfOver.toScheme B S hS).map (prod.map (𝟙 c.pt) (c.π.app k₀))) := by
    have h : prod.map (𝟙 c.pt) (c.π.app k₀) ≫ (prod.fst : c.pt ⨯ V.obj k₀ ⟶ c.pt) = prod.fst := by
      simp
    have : LocallyOfFiniteType ((g ≫ (BigFppfOver.toScheme B S hS).map
        (prod.map (𝟙 c.pt) (c.π.app k₀))) ≫ (BigFppfOver.toScheme B S hS).map prod.fst) := by
      rwa [Category.assoc, ← Functor.map_comp, h]
    exact locallyOfFiniteType_of_comp _ ((BigFppfOver.toScheme B S hS).map prod.fst)
  exact EventualLimit.exists_isClosedImmersion_comp_π_app_of_isAffine
    ((V ⋙ prod.functor.obj c.pt) ⋙ BigFppfOver.toScheme B S hS) _
    (isLimitOfPreserves (BigFppfOver.toScheme B S hS)
      (isLimitOfPreserves (prod.functor.obj c.pt) hc)) g hg k₀ hgft

/-- Products with a fixed object of the site preserve cofiltered limits. -/
private theorem preservesLimitsOfShape_prod_functor_flip_obj {J : Type u} [Category.{u} J]
    [IsCofiltered J] (W : BigFppfOver B S hS) :
    PreservesLimitsOfShape J (prod.functor.flip.obj W) := by
  have : IsConnected J := IsCofiltered.isConnected J
  have := prod_preservesConnectedLimits (J := J) W
  exact preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun V ↦ prod.braiding W V)
    (fun f ↦ braid_natural (𝟙 W) f) : prod.functor.obj W ≅ prod.functor.flip.obj W)

include hSaff hVaff in
/-- Let `U` be the limit of a cofiltered system of fewer affine charts `U_k` than the cutoff, of
uniformly bounded size. A morphism to `U_k ×_S U_k` which is locally of finite type, with
quasi-compact and quasi-separated source, becomes a closed immersion after base change to
`U_j ×_S U_k` for some `j`, if it does so after base change to `U ×_S U_k`. -/
theorem exists_isClosedImmersion_pullback_snd_prodMap_of_size_le
    (hK : #K < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hVsize : ∀ j, ((BigFppfOver.toScheme B S hS).obj (V.obj j)).size ≤ μ)
    {c : Cone V} (hc : IsLimit c) (k : K) {T : BigFppfOver B S hS} (m : T ⟶ V.obj k ⨯ V.obj k)
    (hmft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map m))
    (hmqc : CompactSpace ((BigFppfOver.toScheme B S hS).obj T))
    (hmqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T))
    (hlim : _root_.AlgebraicGeometry.IsClosedImmersion
      (pullback.snd ((BigFppfOver.toScheme B S hS).map m)
        ((BigFppfOver.toScheme B S hS).map (prod.map (c.π.app k) (𝟙 (V.obj k)))))) :
    ∃ (i : K) (hi : i ⟶ k), _root_.AlgebraicGeometry.IsClosedImmersion
      (pullback.snd ((BigFppfOver.toScheme B S hS).map m)
        ((BigFppfOver.toScheme B S hS).map (prod.map (V.map hi) (𝟙 (V.obj k))))) := by
  let P := prod.functor.flip.obj (V.obj k)
  have : PreservesLimitsOfShape K P :=
    preservesLimitsOfShape_prod_functor_flip_obj B S hS (V.obj k)
  let E := (V ⋙ P) ⋙ BigFppfOver.toScheme B S hS
  have hE (j : K) : IsAffine (E.obj j) :=
    isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ (hVaff j) (hVaff k)
  have := BigFppfOver.preservesLimit_toScheme_of_size_le (V ⋙ P) hE hK hμ fun j ↦
    (size_toScheme_obj_prod_le B S hS (V.obj j) (V.obj k)).trans (max_le (hVsize j) (hVsize k))
  have {i j : K} (g : i ⟶ j) : _root_.AlgebraicGeometry.IsAffineHom (E.map g) :=
    have := hE i
    have := hE j
    isAffineHom_of_isAffine _
  have : CompactSpace (E.obj k) := Scheme.compactSpace_of_isAffine _
  let X₀ : Over (E.obj k) := Over.mk ((BigFppfOver.toScheme B S hS).map m)
  let f : X₀ ⟶ Over.mk (𝟙 (E.obj k)) := Over.homMk ((BigFppfOver.toScheme B S hS).map m)
    (Category.comp_id _)
  have : CompactSpace X₀.left := hmqc
  have : QuasiSeparatedSpace X₀.left := hmqs
  have : CompactSpace (Over.mk (𝟙 (E.obj k))).left := ‹CompactSpace (E.obj k)›
  have : QuasiSeparatedSpace (Over.mk (𝟙 (E.obj k))).left :=
    (inferInstance : QuasiSeparatedSpace (E.obj k))
  have : LocallyOfFiniteType f.left := hmft
  have : _root_.AlgebraicGeometry.IsClosedImmersion ((Over.pullback
      (((BigFppfOver.toScheme B S hS).mapCone (P.mapCone c)).π.app k)).map f).left :=
    (prop_overPullback_map_left_iff_pullback_snd
      (@_root_.AlgebraicGeometry.IsClosedImmersion) _ _).mpr hlim
  obtain ⟨i, hi, hres⟩ := exists_isClosedImmersion_baseChange_of_isLimit E _
    (isLimitOfPreserves (BigFppfOver.toScheme B S hS) (isLimitOfPreserves P hc)) k X₀ _ f
  exact ⟨i, hi, (prop_overPullback_map_left_iff_pullback_snd
    (@_root_.AlgebraicGeometry.IsClosedImmersion) _ _).mp hres⟩

end ProductDiagrams

/-! ### The bound passes to the two reductions of the proof -/

/-- Let `D` be a system of algebraic spaces over `S` with affine transition morphisms and uniformly
bounded base changes, and let `k : S ⟶ S'` be a morphism of the site. Then the system of
relocalizations of the stages along `k` has uniformly bounded base changes. -/
theorem baseChangeSizeBounded_relocalize {J : Type u} [Category.{u} J] {S' : Scheme.{u}}
    (hS' : B.Contains S') (k : B.obj hS ⟶ B.obj hS')
    (D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hD : ∀ j, IsAlgebraicSpace B S hS (D.obj j))
    (hAffine : ∀ {i j : J} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hB : BaseChangeSizeBounded B S hS D) :
    BaseChangeSizeBounded B S' hS' (D ⋙ OverShriek.relocalizePresheafFunctor k) := by
  intro i₀ Z g
  obtain ⟨ψ, hψ, σ, hg⟩ := OverShriek.exists_eq_relocalizeYonedaFactorIso_comp k g
  obtain ⟨μ, hμ, hb⟩ := hB i₀ (Over.mk ψ) σ
  refine ⟨μ, hμ, fun k' W p q hpq ↦ ?_⟩
  have hrep : yoneda.relativelyRepresentable (D.map k'.hom) :=
    (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS
      (hD k'.left) (hD i₀) (hAffine k'.hom)).1
  have hpb₀ := hrep.isPullback σ
  have hsize := hb k' (hrep.pullback σ) (hrep.fst σ) (yoneda.map (hrep.snd σ)) hpb₀
  have hpb₁ := OverShriek.isPullback_map_relocalize_of_factor k hψ hg hpb₀
  let e := yoneda.preimageIso (hpq.isoIsPullback _ _ hpb₁)
  rw [Scheme.size_congr ((BigFppfOver.toScheme B S' hS').mapIso e)]
  exact hsize

/-- For an inverse system of presheaves over `Y` with uniformly bounded base changes, the system of
its base changes along `u : T ⟶ Y` has uniformly bounded base changes. -/
theorem baseChangeSizeBounded_baseChangeOverSystem {I : Type u} [Preorder I]
    {T Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Dsys : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : Dsys ⟶ (Functor.const Iᵒᵖ).obj Y) (u : T ⟶ Y)
    (hB : BaseChangeSizeBounded B S hS Dsys) :
    BaseChangeSizeBounded B S hS (baseChangeOverSystem B S hS Dsys t u) := by
  intro i₀ Z g
  obtain ⟨μ, hμ, hb⟩ := hB i₀ Z (g ≫ pullback.fst (t.app i₀) u)
  refine ⟨μ, hμ, fun k W p q hpq ↦ hb k W (p ≫ pullback.fst (t.app k.left) u) q ?_⟩
  exact hpq.paste_horiz (isPullback_baseChangeOverMap B S hS (t.app k.left) (t.app i₀)
    (Dsys.map k.hom) (by simp) u).flip

/-! ### Separatedness descends to a stage -/

/-- A quasi-compact algebraic space has an affine chart which is surjective and étale, both in the
sense of morphisms of presheaves on the underlying schemes. -/
private theorem exists_affine_chart_presheaf_etale_surjective
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hFqc : IsQuasiCompactSpace B S hS F) :
    ∃ (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf q ∧
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf q := by
  obtain ⟨U, q, hU, hqS, hqE⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS F hF).mp hFqc
  exact ⟨U, q, hU, hqS, (isEtale_iff_presheaf_of_yoneda B S hS q).mp hqE⟩

/-- The first projection `U ×_F U ⟶ U` of the kernel pair of an étale chart `U ⟶ F`, written through
`U ×_S U`, is locally of finite type. -/
private theorem locallyOfFiniteType_kernelPairToProd_comp_fst {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hq : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hq.rep) ≫
      (BigFppfOver.toScheme B S hS).map prod.fst) := by
  have h : kernelPairToProd B S hS hq.rep ≫ prod.fst = hq.rep.fst' q := prod.lift_fst _ _
  have : Etale ((BigFppfOver.toScheme B S hS).map (hq.rep.fst' q)) :=
    hq.property q (yoneda.map (hq.rep.snd q)) (hq.rep.fst' q) (hq.rep.isPullback' q).flip
  rw [← Functor.map_comp, h]
  infer_instance

/-- Over an affine base, the kernel pair `U ×_F U` of an étale chart `U ⟶ F` with `U` affine is a
quasi-separated scheme. -/
private theorem quasiSeparatedSpace_pullback_of_isAffine (hSaff : IsAffine S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hq : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj (hq.rep.pullback q)) := by
  have := (locallyOfFiniteType_and_mono_toScheme_kernelPairToProd B S hS q hq).2
  have := isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ hU hU
  exact quasiSeparatedSpace_of_quasiSeparated
    ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hq.rep))

/-- Let `U ⟶ V` be a morphism of affine schemes over the affine scheme `S`. A morphism to `U ×_S U`
is a closed immersion if its composite to `U ×_S V` is one. -/
private theorem isClosedImmersion_of_comp_prodMap (hSaff : IsAffine S) {R U V : BigFppfOver B S hS}
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) (g : R ⟶ U ⨯ U) (a : U ⟶ V)
    (h : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (g ≫ prod.map (𝟙 U) a))) :
    _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map g) := by
  have := isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ hU hU
  have := isAffine_toScheme_obj_prod_of_isAffine_base B S hS hSaff _ _ hU hV
  have : _root_.AlgebraicGeometry.IsAffineHom
      ((BigFppfOver.toScheme B S hS).map (prod.map (𝟙 U) a)) := isAffineHom_of_isAffine _
  rw [Functor.map_comp] at h
  exact _root_.AlgebraicGeometry.IsClosedImmersion.of_comp _
    ((BigFppfOver.toScheme B S hS).map (prod.map (𝟙 U) a))

section Charts

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {i₀ : I}
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}
  {C : AffineChartSystem B S hS i₀ D U₀ f₀}

/-- Let `U_k ⟶ X_k` be the étale charts of a system of algebraic spaces with separated limit,
obtained from one stage by base change, and let `U = lim U_k`. For some `k` the base change of `U_k
×_{X_k} U_k ⟶ U_k ×_S U_k` to `U ×_S U_k` is a closed immersion. -/
private theorem exists_isClosedImmersion_pullback_snd_kernelPairToProd (hSaff : IsAffine S)
    (L : C.LimitBridge) (hK : #(Over i₀) < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hC : ∀ j, ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj j)).size ≤ μ)
    (hsep : IsSeparatedOver B S hS (limit D))
    (hq : ∀ j, (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (C.stageMap j)) :
    ∃ k : Over i₀, _root_.AlgebraicGeometry.IsClosedImmersion
      (pullback.snd ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS (hq k).rep))
        ((BigFppfOver.toScheme B S hS).map
          (prod.map (L.cone.π.app k) (𝟙 (C.siteDiagram.obj k))))) := by
  have hL : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf L.toLimit :=
    presheaf_of_isPullback B S hS (L.isPullback_stage (Over.mk (𝟙 i₀))).flip (hq _)
  obtain ⟨k, hk⟩ := exists_isClosedImmersion_comp_prodMap_π_of_size_le B S hS hSaff
    C.siteDiagram C.isAffine_obj hK hμ hC L.isLimit L.isAffine_pt _
    (isClosedImmersion_kernelPairToProd_of_isSeparatedOver B S hS hsep hL.rep) (Over.mk (𝟙 i₀))
    (locallyOfFiniteType_kernelPairToProd_comp_fst B S hS hL)
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨ρ, hρ⟩ := exists_isPullback_kernelPairToProd_prodMap B S hS (limit.π D k.left)
    (hq k).rep hL.rep (L.cone.π.app k) (L.isPullback_stage k)
  refine ⟨k, (prop_snd_iff_of_isPullback (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
    (hρ.map (BigFppfOver.toScheme B S hS)) (IsPullback.of_hasPullback _ _)).mp ?_⟩
  rw [Functor.map_comp]
  exact hk k (𝟙 k)

/-- Let `U_i ⟶ X_i` be the étale charts of a system of quasi-separated algebraic spaces with
separated limit, obtained from one stage by base change. For some `i` the morphism
`U_i ×_{X_i} U_i ⟶ U_i ×_S U_i` is a closed immersion. -/
private theorem exists_isClosedImmersion_kernelPairToProd
    (hSaff : IsAffine S) (L : C.LimitBridge) (hK : #(Over i₀) < B.cutoff) {μ : Cardinal.{u}}
    (hμ : μ < B.cutoff)
    (hC : ∀ j, ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj j)).size ≤ μ)
    (hsep : IsSeparatedOver B S hS (limit D))
    (hqs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
    (hq : ∀ j, (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (C.stageMap j)) :
    ∃ i : Over i₀, _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS (hq i).rep)) := by
  obtain ⟨k, hk⟩ := exists_isClosedImmersion_pullback_snd_kernelPairToProd B S hS hSaff L hK hμ hC
    hsep hq
  have hc : CompactSpace ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj k)) :=
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj (C.siteDiagram.obj k)) := C.isAffine_obj k
    Scheme.compactSpace_of_isAffine _
  obtain ⟨i, hi, hres⟩ := exists_isClosedImmersion_pullback_snd_prodMap_of_size_le B S hS hSaff
    C.siteDiagram C.isAffine_obj hK hμ hC L.isLimit k (kernelPairToProd B S hS (hq k).rep)
    (locallyOfFiniteType_and_mono_toScheme_kernelPairToProd B S hS (C.stageMap k) (hq k)).1
    (compactSpace_of_isAbsolutelyQuasiSeparated B S hS (hqs k.left)
      ((hq k).rep.isPullback' (C.stageMap k)) hc hc)
    (quasiSeparatedSpace_pullback_of_isAffine B S hS hSaff (C.isAffine_obj k) (hq k)) hk
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨ρ, hρ⟩ := exists_isPullback_kernelPairToProd_prodMap B S hS (D.map hi.left) (hq k).rep
    (hq i).rep (C.siteDiagram.map hi) (AffineChartSystem.isPullback_map B S hS i₀ D U₀ f₀ C hi)
  exact ⟨i, isClosedImmersion_of_comp_prodMap B S hS hSaff (C.isAffine_obj i) (C.isAffine_obj k) _
    (C.siteDiagram.map hi) ((prop_snd_iff_of_isPullback
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u}) (hρ.map (BigFppfOver.toScheme B S hS))
      (IsPullback.of_hasPullback _ _)).mpr hres)⟩

end Charts

section Descent


namespace DescentSituation

/-- [Stacks Project, Tag 084T] over an affine base scheme, for a system bounded by the cutoff: if
the limit of the inverse system is separated, then some stage is separated. -/
theorem exists_isAbsolutelySeparated_system_obj_of_isAffine_of_isCutoffBoundedSystem
    (hSaff : IsAffine S) {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hDc : IsCutoffBoundedSystem B S hS D.system)
    (hX : IsAbsolutelySeparated B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAbsolutelySeparated B S hS (D.system.obj (op i)) := by
  have : Nonempty I := ⟨D.base⟩
  have : IsFiltered I := inferInstance
  obtain ⟨hSize, ⟨ν, hν, hHom⟩, hB⟩ := hDc
  have e : D.limitCone.pt ≅ limit D.system := D.isLimit.conePointUniqueUpToIso (limit.isLimit _)
  have hsep : IsSeparatedOver B S hS (limit D.system) :=
    (isAbsolutelySeparated_iff_isSeparatedOver B S hS hSaff (D.limitAlgebraicSpace.of_iso e)).mp
      (isAbsolutelySeparated_of_isSeparated B S hS hX (isSeparated_of_isIso B S hS e.inv))
  obtain ⟨U₀, chart, hU₀, hchart, hchart'⟩ := exists_affine_chart_presheaf_etale_surjective B S hS
    (D.system.obj (op D.base)) (D.algebraicSpace D.base) (D.quasiCompact D.base)
  let C := affineChartSystem B S hS (op D.base) D.system ⟨U₀, hU₀⟩ chart
    (fun g ↦ D.transition_affine g)
  obtain ⟨μ, hμ, hb⟩ := hB (op D.base) _ chart
  have hq j := presheaf_of_isPullback B S hS (C.isPullback j).flip hchart'
  obtain ⟨i, hi⟩ := exists_isClosedImmersion_kernelPairToProd B S hS hSaff
    (C.limitBridgeOfBaseChangeSizeBounded hSize hν hHom hB)
    (CategoryTheory.mk_over_lt_of_mk_hom_le B.aleph0_lt_cutoff hSize hν hHom (op D.base)) hμ
    (fun j ↦ hb j _ (C.stageMap j) (C.baseMap j) (C.isPullback j)) hsep
    (fun i ↦ D.quasiSeparated i.unop) hq
  exact ⟨i.left.unop, leOfHom i.hom.unop, (isAbsolutelySeparated_iff_isSeparatedOver B S hS hSaff
    (D.algebraicSpace i.left.unop)).mpr
      (isSeparatedOver_of_isClosedImmersion_kernelPairToProd B S hS
      (D.algebraicSpace i.left.unop)
      (presheaf_of_isPullback B S hS (C.isPullback i).flip hchart) (hq i) hi)⟩

/-- If the system of a descent situation is bounded by the cutoff, then so is the system of its view
over the terminal scheme. -/
theorem isCutoffBoundedSystem_viewOverIntegers {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hDc : IsCutoffBoundedSystem B S hS D.system) :
    IsCutoffBoundedSystem B (⊤_ Scheme.{u}) B.contains_terminal
      (D.viewOverIntegers B S hS).system :=
  ⟨hDc.1, hDc.2.1, baseChangeSizeBounded_relocalize B S hS B.contains_terminal (integersMap B S hS)
    D.system
    (fun j ↦ D.algebraicSpace j.unop) D.transition_affine hDc.2.2⟩

/-- [Stacks Project, Tag 084T] for a system bounded by the cutoff: if the limit of the inverse
system is separated, then some stage is separated. -/
theorem exists_isAbsolutelySeparated_system_obj_of_isCutoffBoundedSystem {I : Type u}
    [Preorder I] [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)
    (hDc : IsCutoffBoundedSystem B S hS D.system)
    (hX : IsAbsolutelySeparated B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAbsolutelySeparated B S hS (D.system.obj (op i)) := by
  obtain ⟨i, hi, hres⟩ :=
    exists_isAbsolutelySeparated_system_obj_of_isAffine_of_isCutoffBoundedSystem
      B (⊤_ Scheme.{u}) B.contains_terminal inferInstance (D.viewOverIntegers B S hS)
      (isCutoffBoundedSystem_viewOverIntegers B S hS D hDc)
      ((isAbsolutelySeparated_viewOverIntegers_iff B S hS D.limitCone.pt).2 hX)
  exact ⟨i, hi, (isAbsolutelySeparated_viewOverIntegers_iff B S hS
    (D.system.obj (op i))).1 hres⟩

end DescentSituation

end Descent

/-! ### Separatedness over a base algebraic space at a late stage -/

section SeparatedOverBase

variable {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]

/-- [Stacks Project, Tag 086X] for a system bounded by the cutoff. Let `Y` be a quasi-separated
algebraic space over `S` and let `X = lim X_i` be a directed limit over `Y`, with affine transition
morphisms, of quasi-compact and quasi-separated algebraic spaces. If `X ⟶ Y` is separated, then
`X_i ⟶ Y` is separated for all sufficiently large `i`. -/
theorem DescentSituation.exists_isSeparated_system_app_of_isCutoffBoundedSystem
    (D : DescentSituation B S hS I) (hDc : IsCutoffBoundedSystem B S hS D.system)
    (hY : IsAlgebraicSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (t : D.system ⟶ (Functor.const Iᵒᵖ).obj Y) (f : D.limitCone.pt ⟶ Y)
    (hf : ∀ j, D.limitCone.π.app j ≫ t.app j = f) (hsep : IsSeparated B S hS f) :
    ∃ i, D.base ≤ i ∧ ∀ k, i ≤ k → IsSeparated B S hS (t.app (op k)) := by
  obtain ⟨U₀, q₀, hU₀, hq₀, hq₀'⟩ := exists_affine_chart_presheaf_etale_surjective B S hS
    (D.system.obj (op D.base)) (D.algebraicSpace D.base) (D.quasiCompact D.base)
  let g := q₀ ≫ t.app (op D.base)
  obtain ⟨i, hbi, hi⟩ :=
    DescentSituation.exists_isAbsolutelySeparated_system_obj_of_isCutoffBoundedSystem B S hS
      (D.baseChangeOver B S hS hY hYqs t f hf U₀ hU₀ g)
      ⟨hDc.1, hDc.2.1, baseChangeSizeBounded_baseChangeOverSystem B S hS D.system t g hDc.2.2⟩
      (isAbsolutelySeparated_of_isSeparated_to_affine B S hS U₀ hU₀ (pullback.snd f g)
        (isSeparated_pullback B S hS _ g hsep))
  replace hbi : D.base ≤ i := hbi
  obtain ⟨W, v, w, hpb⟩ := D.transition_affine (homOfLE hbi).op ⟨U₀, hU₀⟩ q₀
  have hstage : IsSeparated B S hS (t.app (op i)) := by
    refine isSeparated_of_isSeparated_pullbackSnd_of_etaleChart_factorization B S hS
      (D.algebraicSpace i) (t.app (op i)) (presheaf_of_isPullback B S hS hpb.flip hq₀)
      (presheaf_of_isPullback B S hS hpb.flip hq₀') (yoneda.map w) ?_
      ((isSeparated_pullbackSnd_iff_isAbsolutelySeparated B S hS (D.algebraicSpace i)
        (t.app (op i)) U₀ hU₀ g).mpr hi)
    have hτ : D.system.map (homOfLE hbi).op ≫ t.app (op D.base) = t.app (op i) := by simp
    rw [← hτ, ← Category.assoc, hpb.w, Category.assoc]
  refine ⟨i, hbi, fun k hik ↦ ?_⟩
  have hk : D.system.map (homOfLE hik).op ≫ t.app (op i) = t.app (op k) := by simp
  rw [← hk]
  exact isSeparated_comp B S hS _ _
    (isSeparated_of_isAffineHom B S hS (D.system.map (homOfLE hik).op)
      (D.algebraicSpace k) (D.algebraicSpace i) (D.transition_affine _)) hstage

/-- [Stacks Project, Tag 086X] for a system with monomorphic transition morphisms and fewer stages
than the cutoff of the site: if `X ⟶ Y` is separated, then `X_i ⟶ Y` is separated for all
sufficiently large `i`. -/
theorem DescentSituation.exists_isSeparated_system_app_of_mono
    (D : DescentSituation B S hS I) (hI : #I < B.cutoff)
    (hmono : ∀ ⦃i j : Iᵒᵖ⦄ (g : i ⟶ j), Mono (D.system.map g))
    (hY : IsAlgebraicSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (t : D.system ⟶ (Functor.const Iᵒᵖ).obj Y) (f : D.limitCone.pt ⟶ Y)
    (hf : ∀ j, D.limitCone.π.app j ≫ t.app j = f) (hsep : IsSeparated B S hS f) :
    ∃ i, D.base ≤ i ∧ ∀ k, i ≤ k → IsSeparated B S hS (t.app (op k)) :=
  D.exists_isSeparated_system_app_of_isCutoffBoundedSystem B S hS
    (isCutoffBoundedSystem_of_preorder B S hS hI
      (baseChangeSizeBounded_of_mono B S hS D.system fun g ↦ hmono g))
    hY hYqs t f hf hsep

/-- [Stacks Project, Tag 086X] for a system whose transition morphisms are closed immersions, with
fewer stages than the cutoff of the site: if `X ⟶ Y` is separated, then `X_i ⟶ Y` is separated for
all sufficiently large `i`. -/
theorem DescentSituation.exists_isSeparated_system_app_of_isClosedImmersion
    (D : DescentSituation B S hS I) (hI : #I < B.cutoff)
    (hci : ∀ ⦃i j : Iᵒᵖ⦄ (g : i ⟶ j), IsClosedImmersion B S hS (D.system.map g))
    (hY : IsAlgebraicSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (t : D.system ⟶ (Functor.const Iᵒᵖ).obj Y) (f : D.limitCone.pt ⟶ Y)
    (hf : ∀ j, D.limitCone.π.app j ≫ t.app j = f) (hsep : IsSeparated B S hS f) :
    ∃ i, D.base ≤ i ∧ ∀ k, i ≤ k → IsSeparated B S hS (t.app (op k)) :=
  D.exists_isSeparated_system_app_of_mono B S hS hI
    (fun _ _ g ↦ mono_of_isClosedImmersion B S hS _ (hci g)) hY hYqs t f hf hsep

end SeparatedOverBase

end AlgebraicGeometry.Space

end
