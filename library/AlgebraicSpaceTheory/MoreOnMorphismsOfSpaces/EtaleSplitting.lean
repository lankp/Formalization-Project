/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSplitQuasiFinitePart.lean,
EtaleQuasiFinitePart.lean, EtaleSplitDecompositionRestriction.lean,
EtaleSplitFibrePointsIndexed.lean, EtaleSplitPresheafAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.EtaleSplitQuasiFiniteReduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleImageFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence

/-!
# Étale localization of a quasi-finite morphism

Let `f : X ⟶ Y` be a separated morphism of algebraic spaces, locally of finite type, that is
quasi-finite at finitely many points `x₁, …, xₙ` over a point `y`.  After an étale base change of
`Y` around `y`, an open and closed part of `X` is finite over the base and has the points over the
`xᵢ` as its fibre.

## Main results

* `exists_isEtale_isClopen_isFinite`: the statement for every base change of `f`.
* `exists_etale_decomposition_isFinite_of_isQuasiFiniteAt`: the decomposition of the base change.
* `exists_etale_finite_clopen_part`: the case of one point.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 082H, 0ADU
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- A fibre product along a composite `ν ≫ g` is a fibre product along `ν` of the one along `g`. -/
theorem CategoryTheory.IsPullback.exists_lift_comp {C : Type*} [Category* C]
    {P U Z X Y : C} {p : P ⟶ U} {q : P ⟶ X} {ν : U ⟶ Z} {g : Z ⟶ Y} {f : X ⟶ Y} [HasPullback g f]
    (sq : IsPullback p q (ν ≫ g) f) :
    ∃ r : P ⟶ pullback g f, r ≫ pullback.fst g f = p ≫ ν ∧ r ≫ pullback.snd g f = q ∧
      IsPullback p r ν (pullback.fst g f) := by
  have h₁ := pullback.lift_fst (p ≫ ν) q (by rw [Category.assoc, sq.w])
  have h₂ := pullback.lift_snd (p ≫ ν) q (by rw [Category.assoc, sq.w])
  exact ⟨_, h₁, h₂, (IsPullback.of_right (by rw [h₂]; exact sq.flip) h₁
    (IsPullback.of_hasPullback g f).flip).flip⟩

namespace AlgebraicGeometry

/-- The part of a finite decomposition into open subschemes that leaves out one of them is an open
subscheme. -/
private theorem isOpenImmersion_sigmaDesc_some {α : Type} {T : Scheme.{u}}
    {Q : Option α → Scheme.{u}} (ι : ∀ a, Q a ⟶ T) [IsIso (Sigma.desc ι)] :
    IsOpenImmersion (Sigma.desc fun i : α ↦ ι (some i)) := by
  have : IsOpenImmersion (Sigma.desc fun i : α ↦ Sigma.ι Q (some i)) :=
    isOpenImmersion_sigmaDesc (fun i : α ↦ Q (some i)) (fun i : α ↦ Sigma.ι Q (some i))
      fun i j hij ↦ by
        simpa [Function.onFun_apply, disjoint_iff, TopologicalSpace.Opens.ext_iff] using
          disjoint_opensRange_sigmaι Q (some i) (some j) (by simpa using hij)
  have h : (Sigma.desc fun i : α ↦ Sigma.ι Q (some i)) ≫ Sigma.desc ι =
      Sigma.desc fun i : α ↦ ι (some i) :=
    Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  rw [← h]
  infer_instance

/-- The image of a coproduct of schemes is the union of the images. -/
private theorem mem_range_sigmaDesc_iff {α : Type} [Small.{u} α] {T : Scheme.{u}}
    {Q : α → Scheme.{u}} (ι : ∀ a, Q a ⟶ T) (y : T) :
    y ∈ Set.range (Sigma.desc ι) ↔ ∃ a q, ι a q = y := by
  constructor
  · rintro ⟨q', rfl⟩
    obtain ⟨a, q, rfl⟩ : ∃ (a : α) (q : Q a), Sigma.ι Q a q = q' := (sigmaOpenCover Q).exists_eq q'
    exact ⟨a, q, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩
  · rintro ⟨a, q, rfl⟩
    exact ⟨Sigma.ι Q a q, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

/-- Let `Q₀, Q₁, …, Qₘ` be a decomposition of `X ×_Z U` into open subschemes with `Q₁, …, Qₘ` finite
over `U`.  Assume that over a point `u` of `U` the points of `Qᵢ` lie over a point `xᵢ` of `X` and
no point of `Q₀` lies over one of the `xᵢ`.  Then for each `κ : V ⟶ U` there is an open subscheme of
`X ×_Z V`, finite over `V`, whose points over a point `v` with `κ v = u` are those over the `xᵢ`. -/
private theorem exists_isOpenImmersion_isFinite {X Z U V : Scheme.{u}} (f : X ⟶ Z) (g : U ⟶ Z)
    (κ : V ⟶ U) {w : V ⟶ Z} (hw : κ ≫ g = w) {m : ℕ} {Q : Option (Fin m) → Scheme.{u}}
    (ι : ∀ a, Q a ⟶ pullback f g) [IsIso (Sigma.desc ι)]
    (hι : ∀ i, IsFinite (ι (some i) ≫ pullback.snd f g)) {v : V} {x : Fin m → X}
    (h₁ : ∀ i q, (ι (some i) ≫ pullback.snd f g) q = κ v → (ι (some i) ≫ pullback.fst f g) q = x i)
    (h₀ : ∀ q, (ι none ≫ pullback.snd f g) q = κ v → ∀ i, (ι none ≫ pullback.fst f g) q ≠ x i) :
    ∃ (T : Scheme.{u}) (θ : T ⟶ pullback f w), IsOpenImmersion θ ∧
      IsFinite (θ ≫ pullback.snd f w) ∧
      ∀ y, pullback.snd f w y = v → (y ∈ Set.range θ ↔ pullback.fst f w y ∈ Set.range x) := by
  subst hw
  let j : (∐ fun i ↦ Q (some i)) ⟶ pullback f g := Sigma.desc fun i ↦ ι (some i)
  have : IsOpenImmersion j := isOpenImmersion_sigmaDesc_some ι
  let ρ : pullback f (κ ≫ g) ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ κ)
      (by rw [pullback.condition, Category.assoc])
  have hρ₁ : ρ ≫ pullback.fst f g = pullback.fst f (κ ≫ g) := pullback.lift_fst ..
  have hρ₂ : ρ ≫ pullback.snd f g = pullback.snd f (κ ≫ g) ≫ κ := pullback.lift_snd ..
  have sq : IsPullback ρ (pullback.snd f (κ ≫ g)) (pullback.snd f g) κ :=
    IsPullback.of_right (by rw [hρ₁]; exact IsPullback.of_hasPullback f (κ ≫ g)) hρ₂
      (IsPullback.of_hasPullback f g)
  have hj : IsFinite (j ≫ pullback.snd f g) := by
    have h : j ≫ pullback.snd f g = Sigma.desc fun i ↦ ι (some i) ≫ pullback.snd f g :=
      Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    rw [h]; infer_instance
  refine ⟨pullback ρ j, pullback.fst ρ j, inferInstance, MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback ρ j).flip.paste_vert sq) hj, fun y hy ↦ ?_⟩
  have hy₁ : pullback.fst f g (ρ y) = pullback.fst f (κ ≫ g) y := by
    rw [← Scheme.Hom.comp_apply, hρ₁]
  have hy₂ : pullback.snd f g (ρ y) = κ v := by
    rw [← Scheme.Hom.comp_apply, hρ₂, Scheme.Hom.comp_apply, hy]
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, mem_range_sigmaDesc_iff, ← hy₁]
  constructor
  · rintro ⟨i, q, hq⟩
    exact ⟨i, by rw [← h₁ i q (by rw [Scheme.Hom.comp_apply, hq, hy₂]), Scheme.Hom.comp_apply, hq]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨_ | i, q, hq⟩ := (mem_range_sigmaDesc_iff ι (ρ y)).mp ((Sigma.desc ι).surjective _)
    · exact (h₀ q (by rw [Scheme.Hom.comp_apply, hq, hy₂]) i
        (by rw [Scheme.Hom.comp_apply, hq, hi])).elim
    · exact ⟨i, q, hq⟩

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `τ : Z ⟶ Y`, `ν : V ⟶ Y` and `ζ : T ⟶ V` be morphisms in the site.  An open immersion
`θ : T ⟶ Z ×_Y V` of schemes over `V` comes from a morphism in the site. -/
private theorem exists_lift_of_openImmersion {Y V T Z : BigFppfOver B S hS} (ν : V ⟶ Y)
    (τ : Z ⟶ Y) (ζ : T ⟶ V)
    (θ : (BigFppfOver.toScheme B S hS).obj T ⟶
      pullback ((BigFppfOver.toScheme B S hS).map τ) ((BigFppfOver.toScheme B S hS).map ν))
    [_root_.AlgebraicGeometry.IsOpenImmersion θ]
    (hθ : θ ≫ pullback.snd _ _ = (BigFppfOver.toScheme B S hS).map ζ) :
    ∃ η : T ⟶ pullback τ ν, Etale ((BigFppfOver.toScheme B S hS).map η) ∧
      η ≫ pullback.snd τ ν = ζ ∧ (BigFppfOver.toScheme B S hS).map η ≫
        (PreservesPullback.iso (BigFppfOver.toScheme B S hS) τ ν).hom = θ := by
  let e := PreservesPullback.iso (BigFppfOver.toScheme B S hS) τ ν
  have he : e.inv ≫ (BigFppfOver.toScheme B S hS).map (pullback.snd τ ν) = pullback.snd _ _ :=
    PreservesPullback.iso_inv_snd _ _ _
  let η₀ := B.inclusion.preimage (θ ≫ e.inv)
  have hη₀ : B.inclusion.map η₀ = θ ≫ e.inv := B.inclusion.map_preimage _
  have hη : η₀ ≫ (pullback.snd τ ν).left = ζ.left := B.inclusion.map_injective (by
    rw [Functor.map_comp, hη₀, Category.assoc]
    exact (congrArg (θ ≫ ·) he).trans hθ)
  refine ⟨Over.homMk η₀ (by rw [← Over.w (pullback.snd τ ν), ← Category.assoc, hη, Over.w ζ]),
    ?_, Over.OverMorphism.ext hη, ?_⟩
  · change Etale (B.inclusion.map η₀)
    rw [hη₀]
    infer_instance
  · change B.inclusion.map η₀ ≫ e.hom = θ
    rw [hη₀, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- A point of the scheme `V` is in the image of `η : T ⟶ V` if and only if the corresponding point
of the algebraic space is. -/
private theorem mem_range_pointsMap_yoneda_iff {T V : BigFppfOver B S hS} (η : T ⟶ V)
    (ω : points B S hS (yoneda.obj V)) :
    ω ∈ Set.range (pointsMap B S hS (yoneda.obj T) (yoneda.map η)) ↔
      pointsEquivScheme B S hS V ω ∈ Set.range ((BigFppfOver.toScheme B S hS).map η) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (pointsEquivScheme_pointsMap_yoneda B S hS η t).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨(pointsEquivScheme B S hS T).symm t, (pointsEquivScheme B S hS V).injective ?_⟩
    rw [pointsEquivScheme_pointsMap_yoneda, Equiv.apply_symm_apply, ht]

/-- Let `e` and `e'` be isomorphisms of schemes with `η ≫ e = e' ≫ θ`.  Then `e` maps the image of
`η` to that of `θ`. -/
private theorem mem_range_iff_of_iso_comp_eq {T T' P P' : Scheme.{u}} {η : T ⟶ P} {θ : T' ⟶ P'}
    (e : P ≅ P') (e' : T ≅ T') (h : η ≫ e.hom = e'.hom ≫ θ) (y : P) :
    y ∈ Set.range η ↔ e.hom y ∈ Set.range θ := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e'.hom t, by rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]⟩
  · rintro ⟨t, ht⟩
    refine ⟨e'.inv t, (Scheme.homeoOfIso e).injective ?_⟩
    change e.hom (η (e'.inv t)) = e.hom y
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, Scheme.inv_hom_apply, ht]

/-- Let `b : Z ⟶ P` be an étale chart of an algebraic space over `Y`, `P'` its base change to `V`,
and `η : T ⟶ Z ×_Y V` an étale morphism.  Let `W` be a set of points of `P` in the image of `b`, and
assume that a point of `Z ×_Y V` over a point `v` of `V` is in the image of `T` if and only if it
lies over `W`.  Then the same holds for the points of `P'` over `v` and the composite `T ⟶ P'`. -/
private theorem exists_isEtale_mem_range_iff {P P' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Y V T Z : BigFppfOver B S hS} {k : P ⟶ yoneda.obj Y} {ν : V ⟶ Y} {p : P' ⟶ yoneda.obj V}
    {q : P' ⟶ P} (sq : IsPullback q p k (yoneda.map ν)) {τ : Z ⟶ Y} {b : yoneda.obj Z ⟶ P}
    (hb : IsEtale B S hS b) (hτ : yoneda.map τ = b ≫ k) {ζ : T ⟶ V} (η : T ⟶ pullback τ ν)
    (hη : Etale ((BigFppfOver.toScheme B S hS).map η)) (hηζ : η ≫ pullback.snd τ ν = ζ)
    (v : points B S hS (yoneda.obj V)) {W : Set (points B S hS P)}
    (hW : W ⊆ Set.range (pointsMap B S hS _ b))
    (key : ∀ ω, pointsMap B S hS _ (yoneda.map (pullback.snd τ ν)) ω = v →
      (ω ∈ Set.range (pointsMap B S hS _ (yoneda.map η)) ↔ pointsMap B S hS _ b
        (pointsMap B S hS _ (yoneda.map (pullback.fst τ ν)) ω) ∈ W)) :
    ∃ z : yoneda.obj T ⟶ P', IsEtale B S hS z ∧ z ≫ p = yoneda.map ζ ∧
      ∀ a, pointsMap B S hS P' p a = v →
        (a ∈ Set.range (pointsMap B S hS _ z) ↔ pointsMap B S hS P' q a ∈ W) := by
  have hZ : IsPullback (yoneda.map (pullback.fst τ ν)) (yoneda.map (pullback.snd τ ν)) (b ≫ k)
      (yoneda.map ν) := hτ ▸ (IsPullback.of_hasPullback τ ν).map yoneda
  obtain ⟨c, hcp, hc⟩ : ∃ c, c ≫ p = yoneda.map (pullback.snd τ ν) ∧
      IsPullback (yoneda.map (pullback.fst τ ν)) c b q :=
    ⟨_, sq.lift_snd _ _ _, IsPullback.of_bot' hZ sq⟩
  refine ⟨yoneda.map η ≫ c, ?_, by rw [Category.assoc, hcp, ← Functor.map_comp, hηζ], fun a ha ↦
    ⟨?_, fun h ↦ ?_⟩⟩
  · have := isMultiplicative_presheaf_etale B S hS
    exact isEtale_of_presheaf_etale B S hS (MorphismProperty.comp_mem _ _ _
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ η).mpr hη)
      (presheaf_of_isPullback B S hS hc (presheaf_etale_of_isEtale B S hS hb)))
  · rintro ⟨t, rfl⟩
    rw [pointsMap_comp_apply] at ha ⊢
    rw [← pointsMap_comp_apply, ← hc.w, pointsMap_comp_apply]
    exact (key _ (by rw [← hcp, pointsMap_comp_apply, ha])).mp ⟨t, rfl⟩
  · obtain ⟨s, hs⟩ := hW h
    obtain ⟨ω, hω, rfl⟩ := exists_points_of_isPullback B S hS hc _ a hs
    obtain ⟨t, rfl⟩ := (key ω (by rw [← hcp, pointsMap_comp_apply, ha])).mpr (by rwa [hω, hs])
    exact ⟨t, pointsMap_comp_apply B S hS _ _ t⟩

/-- Let `k : P ⟶ Y` be a separated morphism, locally of finite type, to an affine scheme, that is
quasi-finite at points `w₁, …, wₚ` over a point `u`.  There are an étale morphism `V ⟶ Y` from an
affine scheme, a point `v` of `V` over `u`, and a finite `V`-scheme `T` with an étale morphism to
`P ×_Y V` whose image contains exactly those points over `v` that lie over one of the `wⱼ`. -/
private theorem exists_isEtale_of_isQuasiFiniteAt {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) {Y : BigFppfOver B S hS}
    (hY : IsAffine ((BigFppfOver.toScheme B S hS).obj Y)) {k : P ⟶ yoneda.obj Y}
    (hsep : IsSeparated B S hS k) (hft : IsLocallyOfFiniteType B S hS k)
    (u : points B S hS (yoneda.obj Y)) {n : ℕ} (w : Fin n → points B S hS P)
    (hwu : ∀ j, pointsMap B S hS P k (w j) = u) (hw : ∀ j, IsQuasiFiniteAt B S hS k (w j)) :
    ∃ (V T : BigFppfOver B S hS) (ν : V ⟶ Y) (ζ : T ⟶ V) (v : points B S hS (yoneda.obj V)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ IsEtale B S hS (yoneda.map ν) ∧
      pointsMap B S hS _ (yoneda.map ν) v = u ∧
      _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map ζ) ∧
      ∀ {P' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : P' ⟶ yoneda.obj V} {q : P' ⟶ P},
        IsPullback q p k (yoneda.map ν) → ∃ z : yoneda.obj T ⟶ P', IsEtale B S hS z ∧
          z ≫ p = yoneda.map ζ ∧ ∀ a, pointsMap B S hS P' p a = v →
            (a ∈ Set.range (pointsMap B S hS _ z) ↔ pointsMap B S hS P' q a ∈ Set.range w) := by
  obtain ⟨Z, b, τ, m, x, U, -, Q, ι, -, -, hι, x', hfin, -, hb, hτ, hx, hfib, hnone, hxw, hwb⟩ :=
    exists_etaleNeighbourhood_decomposition_of_isQuasiFiniteAt B S hS hP hY k hsep hft u w hwu hw
  obtain ⟨V, ν, κ, v, hV, -, hκ, hν, hκv, hνv⟩ :=
    exists_affine_siteObject_of_etaleNeighborhood B S hS hY U
  obtain ⟨T₀, θ, _, _, hθ⟩ := exists_isOpenImmersion_isFinite _ U.toBase κ hκ ι hfin (v := v)
    (x := x)
    (fun i q hq ↦ by
      have h : q ∈ ({x' i} : Set (Q (some i))) := hfib i ▸ hq.trans hκv
      rw [Set.mem_singleton_iff.mp h, hx])
    fun q hq ↦ hnone q (hq.trans hκv)
  obtain ⟨T, ζ, e, hζ⟩ := exists_siteObject_toScheme_map_eq B S hS
    (contains_of_locallyOfFiniteType_of_quasiCompact B S hS (θ ≫ pullback.snd _ _)) _
  obtain ⟨η, hη, hηζ, hηθ⟩ := exists_lift_of_openImmersion B S hS ν τ ζ (e.hom ≫ θ)
    (by rw [Category.assoc, hζ])
  refine ⟨V, T, ν, ζ, (pointsEquivScheme B S hS V).symm v, hV, isEtale_of_presheaf_etale B S hS
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ ν).mpr hν), ?_, ?_,
    fun {P' p q} sq ↦ ?_⟩
  · refine (pointsEquivScheme B S hS Y).injective ?_
    rw [pointsEquivScheme_pointsMap_yoneda, Equiv.apply_symm_apply]
    exact hνv
  · rw [hζ]
    infer_instance
  refine exists_isEtale_mem_range_iff B S hS sq hb hτ η hη hηζ _
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hwb j).choose_spec⟩) fun ω hω ↦ ?_
  rw [mem_range_pointsMap_yoneda_iff, mem_range_iff_of_iso_comp_eq _ e hηθ, hθ,
    ← Scheme.Hom.comp_apply, PreservesPullback.iso_hom_fst, ← pointsEquivScheme_pointsMap_yoneda,
    hxw, Equiv.symm_apply_apply]
  rw [← Scheme.Hom.comp_apply, PreservesPullback.iso_hom_snd,
    ← pointsEquivScheme_pointsMap_yoneda, hω, Equiv.apply_symm_apply]

/-- The base change of a separated morphism is separated. -/
private theorem isSeparated_fst_of_isPullback {X Y Z P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : P ⟶ Z} {q : P ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y} (sq : IsPullback p q g f)
    (hf : IsSeparated B S hS f) : IsSeparated B S hS p := by
  let Q := MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
    (BigFppfOver.toScheme B S hS)
  have : Q.RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) Q
  exact (MorphismProperty.IsStableUnderBaseChange.diagonal (P := Q.presheaf)).of_isPullback
    sq.flip hf

/-- The projection `Z ×_Y X ⟶ Z` is separated if `X ⟶ Y` is. -/
theorem isSeparated_pullbackFst {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : Z ⟶ Y)
    {f : X ⟶ Y} (h : IsSeparated B S hS f) : IsSeparated B S hS (pullback.fst g f) :=
  isSeparated_fst_of_isPullback B S hS (IsPullback.of_hasPullback g f) h

/-- Let `f : X ⟶ Y` be a separated morphism of algebraic spaces, locally of finite type, that is
quasi-finite at points `x₁, …, xₙ` over `y`.  Assume that `f` is quasi-compact or `Y` is decent.
There are an étale morphism `U ⟶ Y` from a scheme and a point `u` of `U` over `y` such that each
base change `P` of `X` to `U` has an open and closed part that is finite over `U` and contains
exactly those points over `u` that lie over one of the `xᵢ`. -/
theorem exists_isEtale_isClopen_isFinite {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (y : points B S hS Y) {n : ℕ} (x : Fin n → points B S hS X)
    (hx : ∀ i, pointsMap B S hS X f (x i) = y) (hft : IsLocallyOfFiniteType B S hS f)
    (hsep : IsSeparated B S hS f) (hqf : ∀ i, IsQuasiFiniteAt B S hS f (x i))
    (hqc : IsQuasiCompact B S hS f ∨ IsDecentSpace B S hS Y) :
    ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ Y) (u : points B S hS (yoneda.obj U)),
      IsEtale B S hS g ∧ pointsMap B S hS _ g u = y ∧
      ∀ {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : P ⟶ yoneda.obj U} {q : P ⟶ X},
        IsPullback p q g f → ∃ T : Set (points B S hS P), _root_.IsClopen T ∧
          IsFinite B S hS ((openSubspaceOfPoints B S hS P T).ι ≫ p) ∧
          ∀ a, pointsMap B S hS P p a = u →
            (a ∈ T ↔ pointsMap B S hS P q a ∈ Set.range x) := by
  obtain ⟨Y₀, g₀, u₀, hY₀, hg₀, hu₀, hfin⟩ :=
    exists_affine_etale_neighbourhood_finite_fibrePoints B S hS hX hY f y x hx hft hqf hqc
  obtain ⟨m, w, -, hw⟩ := hfin.fin_param
  have hY₀' := isAlgebraicSpace_yoneda B S hS Y₀
  have hwj (j) := hw.subset (Set.mem_range_self j)
  obtain ⟨V, T, ν, ζ, v, hV, hν, hv, _, H⟩ := exists_isEtale_of_isQuasiFiniteAt B S hS
    (isAlgebraicSpace_pullback B S hS g₀ f hY₀' hX hY) hY₀ (isSeparated_pullbackFst B S hS g₀ hsep)
    (isLocallyOfFiniteType_pullback_fst B S hS hX hY hY₀' f g₀ hft) u₀ w (fun j ↦ (hwj j).1) fun j ↦
      by
      obtain ⟨i, hi⟩ := (hwj j).2
      rw [isQuasiFiniteAt_iff_of_isPullback B S hS (IsPullback.of_hasPullback g₀ f) hX hY hY₀' hft,
        hi]
      exact hqf i
  refine ⟨V, yoneda.map ν ≫ g₀, v, isEtale_comp B S hS hν hg₀, by
    rw [pointsMap_comp_apply, hv, hu₀], fun {P p q} sq ↦ ?_⟩
  obtain ⟨r, hr₁, hr₂, hr⟩ := sq.exists_lift_comp
  obtain ⟨z, hz, hzp, hT⟩ := H hr.flip
  have hV' := isAlgebraicSpace_yoneda B S hS V
  have hP : IsAlgebraicSpace B S hS P := isAlgebraicSpace_of_iso B S hS sq.isoPullback.symm
    (isAlgebraicSpace_pullback B S hS _ f hV' hX hY)
  have hps := isSeparated_fst_of_isPullback B S hS sq hsep
  have hpf : IsLocallyOfFiniteType B S hS p :=
    (isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback
      (isPullback_homMk B S hS hX hV' hY hP sq.flip) hft
  refine ⟨_, isClopen_range_pointsMap_of_isEtale_of_isFinite B S hS hP hps hz ζ hzp,
    isFinite_openSubspaceOfPoints_ι_comp B S hS hP hps hpf hz ζ hzp, fun a ha ↦ ?_⟩
  rw [hT a ha, hw, Set.mem_ofPred_eq, ← pointsMap_comp_apply, ← pointsMap_comp_apply, hr₁, hr₂,
    pointsMap_comp_apply, ha, hv]
  exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨rfl, i, hi.symm⟩⟩

/-- An open and closed set of points gives a decomposition of an algebraic space into two open and
closed subspaces. -/
private theorem decomposition_openSubspaceOfPoints {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) {T : Set (points B S hS P)} (hT : _root_.IsClopen T) :
    IsOpenSubspace B S hS (openSubspaceOfPoints B S hS P Tᶜ) ∧
      IsClosedSubspace B S hS (openSubspaceOfPoints B S hS P Tᶜ) ∧
      IsOpenSubspace B S hS (openSubspaceOfPoints B S hS P T) ∧
      IsClosedSubspace B S hS (openSubspaceOfPoints B S hS P T) ∧
      (openSubspaceOfPoints B S hS P Tᶜ ⊔ openSubspaceOfPoints B S hS P T).sheafify
        (BigFppfOver.topology B S hS) = ⊤ ∧
      openSubspaceOfPoints B S hS P Tᶜ ⊓ openSubspaceOfPoints B S hS P T =
        (⊥ : Subfunctor P).sheafify (BigFppfOver.topology B S hS) :=
  ⟨isOpenSubspace_openSubspaceOfPoints B S hS hP _ hT.compl.isOpen,
    isClosedSubspace_openSubspaceOfPoints B S hS hP _ hT.compl.isOpen hT.compl.isClosed,
    isOpenSubspace_openSubspaceOfPoints B S hS hP _ hT.isOpen,
    isClosedSubspace_openSubspaceOfPoints B S hS hP _ hT.isOpen hT.isClosed,
    sheafify_sup_openSubspaceOfPoints_eq_top B S hS _ hT.isOpen hT.isClosed,
    inf_openSubspaceOfPoints_eq_sheafify_bot B S hS _⟩

/-- Let `f : X ⟶ Y` be a separated morphism of algebraic spaces, locally of finite type, that is
quasi-finite at points `x₁, …, xₙ` over `y`.  Assume that `f` is quasi-compact or `Y` is decent.
There are an étale morphism `U ⟶ Y` from a scheme, a point `u` of `U` over `y` and a decomposition
of `U ×_Y X` into open and closed subspaces `W` and `V` with `V` finite over `U`, such that the
points of `V` over `u` lie over the `xᵢ` and no point of `W` over `u` lies over one of the `xᵢ`. -/
@[stacks 082H]
theorem exists_etale_decomposition_isFinite_of_isQuasiFiniteAt
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (y : points B S hS Y) {n : ℕ}
    (x : Fin n → points B S hS X) (hx : ∀ i, pointsMap B S hS X f (x i) = y)
    (hft : IsLocallyOfFiniteType B S hS f) (hsep : IsSeparated B S hS f)
    (hqf : ∀ i, IsQuasiFiniteAt B S hS f (x i))
    (hqc : IsQuasiCompact B S hS f ∨ IsDecentSpace B S hS Y) :
    ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ Y)
      (u : points B S hS (yoneda.obj U)) (W V : Subfunctor (pullback g f)),
      IsEtale B S hS g ∧
      pointsMap B S hS (yoneda.obj U) g u = y ∧
      IsOpenSubspace B S hS W ∧ IsClosedSubspace B S hS W ∧
      IsOpenSubspace B S hS V ∧ IsClosedSubspace B S hS V ∧
      (W ⊔ V).sheafify (BigFppfOver.topology B S hS) = ⊤ ∧
      W ⊓ V = (⊥ : Subfunctor (pullback g f)).sheafify (BigFppfOver.topology B S hS) ∧
      IsFinite B S hS (V.ι ≫ pullback.fst g f) ∧
      (∀ v : points B S hS V.toFunctor,
        pointsMap B S hS V.toFunctor (V.ι ≫ pullback.fst g f) v = u →
          ∃ i, pointsMap B S hS V.toFunctor (V.ι ≫ pullback.snd g f) v = x i) ∧
      (∀ t : points B S hS W.toFunctor,
        pointsMap B S hS W.toFunctor (W.ι ≫ pullback.fst g f) t = u →
          ∀ i, pointsMap B S hS W.toFunctor (W.ι ≫ pullback.snd g f) t ≠ x i) := by
  obtain ⟨U, g, u, hg, hu, H⟩ :=
    exists_isEtale_isClopen_isFinite B S hS hX hY f y x hx hft hsep hqf hqc
  obtain ⟨T, hT, hTf, hTu⟩ := H (IsPullback.of_hasPullback g f)
  obtain ⟨hWo, hWc, hVo, hVc, hsup, hinf⟩ := decomposition_openSubspaceOfPoints B S hS
    (isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS U) hX hY) hT
  refine ⟨U, g, u, _, _, hg, hu, hWo, hWc, hVo, hVc, hsup, hinf, hTf, fun v hv ↦ ?_,
    fun t ht i hi ↦ ?_⟩
  · rw [pointsMap_comp_apply] at hv ⊢
    obtain ⟨i, hi⟩ := (hTu _ hv).mp ((range_pointsMap_ι_openSubspaceOfPoints B S hS T).le ⟨v, rfl⟩)
    exact ⟨i, hi.symm⟩
  · rw [pointsMap_comp_apply] at ht hi
    exact (range_pointsMap_ι_openSubspaceOfPoints B S hS Tᶜ).le ⟨t, rfl⟩
      ((hTu _ ht).mpr ⟨i, hi.symm⟩)

/-- Let `f : X ⟶ Y` be a separated morphism of algebraic spaces, locally of finite type, that is
quasi-finite at `x`.  There are an étale morphism `U ⟶ Y`, a point `u` of `U` over the image of `x`
and a decomposition of `U ×_Y X` into open and closed subspaces `W` and `V` with `V` finite over
`U`, such that `V` has a point over `u` and `x`. -/
@[stacks 0ADU]
theorem exists_etale_finite_clopen_part {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (x : points B S hS X.1) (hft : IsLocallyOfFiniteType B S hS f.hom)
    (hsep : IsSeparated B S hS f.hom) (hqf : IsQuasiFiniteAt B S hS f.hom x) :
    ∃ (U : AlgebraicSpaces B S hS) (g : U ⟶ Y)
      (u : points B S hS U.1)
      (W V : Subfunctor (pullback g.hom f.hom)),
      IsEtale B S hS g.hom ∧
      pointsMap B S hS U.1 g.hom u = pointsMap B S hS X.1 f.hom x ∧
      IsOpenSubspace B S hS W ∧
      IsClosedSubspace B S hS W ∧
      IsOpenSubspace B S hS V ∧
      IsClosedSubspace B S hS V ∧
      (W ⊔ V).sheafify (BigFppfOver.topology B S hS) = ⊤ ∧
      W ⊓ V = (⊥ : Subfunctor (pullback g.hom f.hom)).sheafify
        (BigFppfOver.topology B S hS) ∧
      IsFinite B S hS (V.ι ≫ pullback.fst g.hom f.hom) ∧
      ∃ v : points B S hS V.toFunctor,
        pointsMap B S hS V.toFunctor (V.ι ≫ pullback.snd g.hom f.hom) v = x ∧
        pointsMap B S hS V.toFunctor (V.ι ≫ pullback.fst g.hom f.hom) v = u := by
  -- a scheme is decent, so that the base change to an atlas `A` of `Y` can be used
  obtain ⟨A, φ, hφs, hφ⟩ := Y.2.exists_atlas
  obtain ⟨a₀, ha₀⟩ := isSurjective_of_presheafSurjective B S hS φ hφs (pointsMap B S hS X.1 f.hom x)
  have hA := isAlgebraicSpace_yoneda B S hS A
  have sqA := IsPullback.of_hasPullback φ f.hom
  obtain ⟨x', hx'A, hx'⟩ := exists_points_of_isPullback B S hS sqA a₀ x ha₀
  obtain ⟨U, g, u, hg, hu, H⟩ := exists_isEtale_isClopen_isFinite B S hS
    (isAlgebraicSpace_pullback B S hS φ f.hom hA X.2 Y.2) hA (pullback.fst φ f.hom) a₀
    (fun _ : Fin 1 ↦ x') (fun _ ↦ hx'A)
      (isLocallyOfFiniteType_pullback_fst B S hS X.2 Y.2 hA f.hom φ hft)
    (isSeparated_pullbackFst B S hS φ hsep)
    (fun _ ↦ by rwa [isQuasiFiniteAt_iff_of_isPullback B S hS sqA X.2 Y.2 hA hft, hx'])
    (.inr (isDecentSpace_yoneda B S hS A))
  have hU := isAlgebraicSpace_yoneda B S hS U
  obtain ⟨r, -, hr₂, sq⟩ := (IsPullback.of_hasPullback (g ≫ φ) f.hom).exists_lift_comp
  obtain ⟨T, hT, hTf, hTu⟩ := H sq
  obtain ⟨a, ha, hax⟩ := exists_points_of_isPullback B S hS sq u x' (hu.trans hx'A.symm)
  obtain ⟨v, rfl⟩ := (range_pointsMap_ι_openSubspaceOfPoints B S hS T).ge
    ((hTu a ha).mpr ⟨0, hax.symm⟩)
  obtain ⟨hWo, hWc, hVo, hVc, hsup, hinf⟩ := decomposition_openSubspaceOfPoints B S hS
    (isAlgebraicSpace_pullback B S hS (g ≫ φ) f.hom hU X.2 Y.2) hT
  refine ⟨⟨_, hU⟩, ObjectProperty.homMk (g ≫ φ), u, _, _,
    isEtale_comp B S hS hg ((isEtale_iff_presheaf_of_yoneda B S hS φ).mpr hφ), ?_, hWo, hWc, hVo,
    hVc, hsup, hinf, hTf, v, ?_, ?_⟩
  · exact (pointsMap_comp_apply B S hS g φ u).trans (by rw [hu, ha₀])
  · refine (pointsMap_comp_apply B S hS _ _ v).trans ?_
    change pointsMap B S hS _ (pullback.snd (g ≫ φ) f.hom) _ = x
    rw [← hr₂, pointsMap_comp_apply, hax, hx']
  · exact (pointsMap_comp_apply B S hS _ _ v).trans ha

end Space

end AlgebraicGeometry
