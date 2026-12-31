/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/OpenImmersionEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionQuasiAffineTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace

/-!
# Open immersions of algebraic spaces and effective descent

Open immersions of schemes descend effectively along the surjective étale morphisms of the big fppf
site of `S`.

## Main results

* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isOpenImmersion`: effective
  descent.
* `AlgebraicGeometry.Space.isOpenImmersion_tfae_of_isAlgebraicSpace`: five equivalent conditions for
  a morphism of algebraic spaces to be an open immersion.

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03M4](https://stacks.math.columbia.edu/tag/03M4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

/-- In a cartesian square of schemes the image of the second projection is the inverse image of the
image of the opposite morphism. -/
theorem range_snd_of_isPullback {P X Y Z : Scheme.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    {g₁ : X ⟶ Z} {g₂ : Y ⟶ Z} (sq : IsPullback p₁ p₂ g₁ g₂) :
    Set.range p₂.base = g₂.base ⁻¹' Set.range g₁.base := by
  simpa using Scheme.image_preimage_eq_of_isPullback sq Set.univ

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace Space

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}

/-- The restriction of a section `x` along `k` corresponds to the composite of `yoneda.map k` and
the morphism that corresponds to `x`. -/
public theorem map_op_eq_yonedaEquiv {C : Type*} [Category.{v} C] {F : Cᵒᵖ ⥤ Type v}
    {T : Cᵒᵖ} (x : F.obj T) {Z : C} (k : Z ⟶ T.unop) :
    F.map k.op x = yonedaEquiv (yoneda.map k ≫ yonedaEquiv.symm x) := by
  rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- The morphism that corresponds to a section `x` of `X ×[Y] yoneda.obj a` lies over the second
component of `x`. -/
theorem yonedaEquiv_symm_comp_pullback_snd {T : (BigFppfOver B S hS)ᵒᵖ}
    (x : (pullback f h).obj T) :
    yonedaEquiv.symm x ≫ pullback.snd f h =
      yoneda.map ((pullback.snd f h).app T x) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]

/-- Let `A` be the base change of `f` along `yoneda.map q ≫ h`. A section `xt` of `X ×[Y] yoneda.obj
a` over `s : T ⟶ a` and morphisms with `p₁ ≫ s = p₂ ≫ q` give the section of `A` with components `p₁
≫ xt` and `p₂`. -/
theorem exists_lift_of_descentDatum (sq : IsPullback m r f (yoneda.map q ≫ h))
    {T T' : BigFppfOver B S hS} (xt : yoneda.obj T ⟶ pullback f h) {s : T ⟶ a}
    (hxs : xt ≫ pullback.snd f h = yoneda.map s)
    (p₁ : T' ⟶ T) (p₂ : T' ⟶ c) (hp : p₁ ≫ s = p₂ ≫ q) :
    ∃ α : yoneda.obj T' ⟶ A, α ≫ m = yoneda.map p₁ ≫ xt ≫ pullback.fst f h ∧
      α ≫ r = yoneda.map p₂ := by
  refine ⟨sq.lift (yoneda.map p₁ ≫ xt ≫ pullback.fst f h) (yoneda.map p₂) ?_,
    sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  calc (yoneda.map p₁ ≫ xt ≫ pullback.fst f h) ≫ f
      = yoneda.map p₁ ≫ (xt ≫ pullback.snd f h) ≫ h := by
        rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition]
    _ = yoneda.map (p₂ ≫ q) ≫ h := by
        rw [hxs, ← Category.assoc, ← Functor.map_comp, hp]
    _ = yoneda.map p₂ ≫ yoneda.map q ≫ h := by rw [Functor.map_comp, Category.assoc]

/-- If `u ≫ v' = v`, then the image of `v` lies in the image of `v'`. -/
private theorem range_map_subset_of_comp_eq {P P' Q : BigFppfOver B S hS} (u : P ⟶ P')
    (v : P ⟶ Q) (v' : P' ⟶ Q) (h : u ≫ v' = v) :
    Set.range ((BigFppfOver.toScheme B S hS).map v).base ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map v').base := by
  rintro x ⟨y, rfl⟩
  exact ⟨((BigFppfOver.toScheme B S hS).map u).base y, by
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, h]⟩

/-- The square of schemes of a fibre product in the site is cartesian. -/
private theorem isPullback_map_toScheme_pullback {T a c : BigFppfOver B S hS} (s : T ⟶ a)
    (q : c ⟶ a) :
    IsPullback ((BigFppfOver.toScheme B S hS).map (pullback.fst s q))
      ((BigFppfOver.toScheme B S hS).map (pullback.snd s q))
      ((BigFppfOver.toScheme B S hS).map s) ((BigFppfOver.toScheme B S hS).map q) :=
  (IsPullback.of_hasPullback s q).map (BigFppfOver.toScheme B S hS)

/-- The base change of a surjective étale morphism of the site generates a covering sieve. -/
private theorem sieve_generate_fst_mem_topology {T a c : BigFppfOver B S hS} (s : T ⟶ a)
    (q : c ⟶ a) (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q)) :
    Sieve.generate (Presieve.singleton (pullback.fst s q)) ∈ BigFppfOver.topology B S hS T :=
  sieve_generate_singleton_mem_topology_over B S hS (pullback.fst s q)
    (MorphismProperty.of_isPullback (isPullback_map_toScheme_pullback s q).flip hqs)
    (MorphismProperty.of_isPullback (isPullback_map_toScheme_pullback s q).flip hqe)

/-- Let `A` be the base change of `f` along `yoneda.map q ≫ h` with `q` surjective, represented by
an object over `c`. If a section of `X ×[Y] yoneda.obj a` lies over `s : T ⟶ a`, then the image of
`s` lies in the image under `q` of the image of that object in `c`. -/
theorem range_subset_image_range (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    {T : BigFppfOver B S hS} (xt : yoneda.obj T ⟶ pullback f h) {s : T ⟶ a}
    (hxs : xt ≫ pullback.snd f h = yoneda.map s) :
    Set.range ((BigFppfOver.toScheme B S hS).map s).base ⊆
      ((BigFppfOver.toScheme B S hS).map q).base ''
        Set.range ((BigFppfOver.toScheme B S hS).map
          (hrep.snd (𝟙 (yoneda.obj c)))).base := by
  rintro t ⟨t0, rfl⟩
  have sqS := isPullback_map_toScheme_pullback s q
  have hp1surj : Surjective ((BigFppfOver.toScheme B S hS).map (pullback.fst s q)) :=
    MorphismProperty.of_isPullback sqS.flip hqs
  obtain ⟨t', ht'⟩ := ((BigFppfOver.toScheme B S hS).map (pullback.fst s q)).surjective t0
  obtain ⟨α, -, hα2⟩ := exists_lift_of_descentDatum sq xt hxs (pullback.fst s q)
    (pullback.snd s q) pullback.condition
  have hβ : hrep.lift α (pullback.snd s q) (by rw [hα2, Category.comp_id]) ≫
      hrep.snd (𝟙 (yoneda.obj c)) = pullback.snd s q := hrep.lift_snd _ _ _
  refine ⟨((BigFppfOver.toScheme B S hS).map (pullback.snd s q)).base t',
    range_map_subset_of_comp_eq _ _ _ hβ ⟨t', rfl⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← sqS.w, Scheme.Hom.comp_apply, ht']

/-- If `d₁ ≫ q = d₂ ≫ q`, then the image of the base change along `d₁` of the object that represents
`A` lies in the image of the base change along `d₂`. -/
private theorem range_snd_subset (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r) {t : BigFppfOver B S hS} {d₁ d₂ : t ⟶ c}
    (hd : d₁ ≫ q = d₂ ≫ q) :
    Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (yoneda.map d₁))).base ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (yoneda.map d₂))).base := by
  have big (d : t ⟶ c) : IsPullback (hrep.fst (yoneda.map d) ≫ m)
      (yoneda.map (hrep.snd (yoneda.map d))) f (yoneda.map d ≫ yoneda.map q ≫ h) :=
    (hrep.isPullback (yoneda.map d)).paste_horiz sq
  have hw : (hrep.fst (yoneda.map d₁) ≫ m) ≫ f =
      yoneda.map (hrep.snd (yoneda.map d₁)) ≫ yoneda.map d₂ ≫ yoneda.map q ≫ h := by
    rw [(big d₁).w, ← Functor.map_comp_assoc yoneda d₁, hd, Functor.map_comp_assoc]
  refine range_map_subset_of_comp_eq (yoneda.preimage ((big d₂).lift _ _ hw)) _ _
    (yoneda.map_injective ?_)
  rw [Functor.map_comp, yoneda.map_preimage, IsPullback.lift_snd]

/-- The two inverse images in `c ×_a c` of the image in `c` of the object that represents `A` are
equal. -/
theorem preimage_range_eq_preimage_range
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r) :
    ((BigFppfOver.toScheme B S hS).map (pullback.fst q q)).base ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map
          (hrep.snd (𝟙 (yoneda.obj c)))).base =
      ((BigFppfOver.toScheme B S hS).map (pullback.snd q q)).base ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map
          (hrep.snd (𝟙 (yoneda.obj c)))).base := by
  have key (d : Limits.pullback q q ⟶ c) :
      ((BigFppfOver.toScheme B S hS).map d).base ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))).base =
      Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (yoneda.map d))).base := by
    obtain ⟨l, hl⟩ := exists_isPullback_snd_comp B S hS hrep (𝟙 (yoneda.obj c)) d
      (yoneda.map d) (Category.comp_id _)
    exact (range_snd_of_isPullback hl).symm
  rw [key, key]
  exact Set.Subset.antisymm (range_snd_subset sq hrep pullback.condition)
    (range_snd_subset sq hrep pullback.condition.symm)

/-- The inverse image under `q` of the image under `q` of the object that represents `A` is its
image in `c`. -/
private theorem preimage_image_range_subset (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r) :
    ((BigFppfOver.toScheme B S hS).map q).base ⁻¹' (((BigFppfOver.toScheme B S hS).map q).base ''
        Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))).base) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))).base := by
  rw [← Scheme.image_preimage_eq_of_isPullback (isPullback_map_toScheme_pullback q q),
    preimage_range_eq_preimage_range sq hrep]
  exact Set.image_preimage_subset _ _

/-- If the base change `r` of `f` along `yoneda.map q ≫ h` is a monomorphism and `q` is surjective
and étale, then `X ×[Y] yoneda.obj a ⟶ yoneda.obj a` is locally injective for the fppf topology. -/
theorem isLocallyInjective_pullback_snd (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrmono : Mono r) (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q)) :
    Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) (pullback.snd f h) := by
  constructor
  intro T x y hxy
  obtain ⟨s, hs⟩ : ∃ s : T.unop ⟶ a, (pullback.snd f h).app T x = s := ⟨_, rfl⟩
  have hx : yonedaEquiv.symm x ≫ pullback.snd f h = yoneda.map s := by
    rw [yonedaEquiv_symm_comp_pullback_snd, hs]
  have hy : yonedaEquiv.symm y ≫ pullback.snd f h = yoneda.map s := by
    rw [yonedaEquiv_symm_comp_pullback_snd, ← hxy, hs]
  obtain ⟨α, hα1, hα2⟩ := exists_lift_of_descentDatum sq (yonedaEquiv.symm x) hx
    (pullback.fst s q) (pullback.snd s q) pullback.condition
  obtain ⟨α', hα1', hα2'⟩ := exists_lift_of_descentDatum sq (yonedaEquiv.symm y) hy
    (pullback.fst s q) (pullback.snd s q) pullback.condition
  have hαα : α = α' := (cancel_mono r).1 (hα2.trans hα2'.symm)
  have key : yoneda.map (pullback.fst s q) ≫ yonedaEquiv.symm x =
      yoneda.map (pullback.fst s q) ≫ yonedaEquiv.symm y :=
    pullback.hom_ext (by rw [Category.assoc, Category.assoc, ← hα1, ← hα1', hαα])
      (by rw [Category.assoc, Category.assoc, hx, hy])
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (sieve_generate_fst_mem_topology s q hqs hqe)
  rintro Z k ⟨Z', u, bb, hbb, hfac⟩
  cases hbb
  change (pullback f h).map k.op x = (pullback f h).map k.op y
  rw [← hfac, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
    map_op_eq_yonedaEquiv (F := pullback f h) x, key, ← map_op_eq_yonedaEquiv]

/-- A morphism to `yoneda.obj a` whose sections factor through a monomorphism `i : b ⟶ a` factors
through `yoneda.map i`. -/
theorem exists_comp_yoneda_map_eq {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {b : BigFppfOver B S hS}
    (i : b ⟶ a) [Mono i] (φ : F ⟶ yoneda.obj a)
    (hφ : ∀ (T) (x : F.obj T), ∃ g : T.unop ⟶ b, g ≫ i = φ.app T x) :
    ∃ l : F ⟶ yoneda.obj b, l ≫ yoneda.map i = φ := by
  have hlr : Subfunctor.range φ ≤ Subfunctor.range (yoneda.map i) := by
    rintro T _ ⟨x, rfl⟩
    exact hφ T x
  refine ⟨Subfunctor.lift φ hlr ≫ inv (Subfunctor.toRange (yoneda.map i)), ?_⟩
  rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι (yoneda.map i)).symm,
    Subfunctor.lift_ι]

/-- A morphism from `T` to the object that represents `A` gives a section of `X ×[Y] yoneda.obj a`
over the composite `T ⟶ c ⟶ a`. -/
private theorem exists_comp_pullback_snd_eq (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r) {T : BigFppfOver B S hS}
    (v : T ⟶ hrep.pullback (𝟙 (yoneda.obj c))) :
    ∃ ξ : yoneda.obj T ⟶ pullback f h, ξ ≫ pullback.snd f h =
      yoneda.map (v ≫ hrep.snd (𝟙 (yoneda.obj c)) ≫ q) := by
  have hw : hrep.fst (𝟙 (yoneda.obj c)) ≫ r = yoneda.map (hrep.snd (𝟙 (yoneda.obj c))) := by
    simpa using hrep.w (𝟙 (yoneda.obj c))
  refine ⟨yoneda.map v ≫ hrep.fst (𝟙 (yoneda.obj c)) ≫
    pullback.lift m (r ≫ yoneda.map q) (by rw [sq.w, Category.assoc]), ?_⟩
  rw [Category.assoc, Category.assoc, pullback.lift_snd, reassoc_of% hw, Functor.map_comp,
    Functor.map_comp]

/-- Let `i : b ⟶ a` be a monomorphism whose image is the image under `q` of the object that
represents `A`, and let that object be open in `c`. If `q` is surjective and étale, then the
morphism `X ×[Y] yoneda.obj a ⟶ yoneda.obj b` is locally surjective for the fppf topology. -/
private theorem isLocallySurjective_of_comp_yoneda_map_eq
    (sq : IsPullback m r f (yoneda.map q ≫ h)) (hrep : yoneda.relativelyRepresentable r)
    (hopen : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q))
    {b : BigFppfOver B S hS} (i : b ⟶ a) [Mono i]
    (hi : Set.range ((BigFppfOver.toScheme B S hS).map i).base =
      ((BigFppfOver.toScheme B S hS).map q).base ''
        Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))).base)
    {l : pullback f h ⟶ yoneda.obj b} (hl : l ≫ yoneda.map i = pullback.snd f h) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) l := by
  constructor
  intro T w
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (sieve_generate_fst_mem_topology (w ≫ i) q hqs hqe)
  rintro Z k ⟨Z', u, bb, hbb, hfac⟩
  cases hbb
  have heq : (u ≫ pullback.snd (w ≫ i) q) ≫ q = (k ≫ w) ≫ i := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hfac, Category.assoc]
  obtain ⟨v, hv⟩ := BigFppfOver.exists_factor_of_range_le (hrep.snd (𝟙 (yoneda.obj c))) hopen
    (u ≫ pullback.snd (w ≫ i) q) (by
      rintro z ⟨z₀, rfl⟩
      refine preimage_image_range_subset sq hrep ?_
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Functor.map_comp, heq,
        Functor.map_comp, Scheme.Hom.comp_apply, ← hi]
      exact ⟨_, rfl⟩)
  obtain ⟨ξ, hξ⟩ := exists_comp_pullback_snd_eq sq hrep v
  have hξl : ξ ≫ l = yoneda.map (k ≫ w) := by
    rw [← cancel_mono (yoneda.map i), Category.assoc, hl, hξ, ← Functor.map_comp, ← heq, ← hv,
      Category.assoc]
  exact ⟨yonedaEquiv ξ, by rw [← yonedaEquiv_comp, hξl, yonedaEquiv_yoneda_map]; rfl⟩

/-- A morphism of sheaves of types that is locally injective and locally surjective is an
isomorphism. -/
private theorem isIso_of_isLocallyBijective {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {F G : Cᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf J F) (hG : Presheaf.IsSheaf J G) (l : F ⟶ G)
    [Presheaf.IsLocallyInjective J l] [Presheaf.IsLocallySurjective J l] : IsIso l := by
  have : IsIso (⟨l⟩ : (⟨F, hF⟩ : Sheaf J (Type u)) ⟶ ⟨G, hG⟩) :=
    (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨‹_›, ‹_›⟩
  exact inferInstanceAs (IsIso ((sheafToPresheaf J (Type u)).map
    (⟨l⟩ : (⟨F, hF⟩ : Sheaf J (Type u)) ⟶ ⟨G, hG⟩)))

/-- Open immersions of schemes descend effectively along the surjective étale morphisms of the big
fppf site of `S`: the condition of [Stacks, Tag 03I2] holds for them. -/
theorem isEffectiveDescentAlongSurjectiveEtale_isOpenImmersion
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u}) := by
  intro X Y f hX hY a c h q hqs hqe A m r sq hr
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  have hrmono : Mono r := mono_of_presheaf
    (fun _ _ g (_ : _root_.AlgebraicGeometry.IsOpenImmersion g) ↦ (inferInstance : Mono g)) hr
  have hopen : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hr.rep.snd (𝟙 (yoneda.obj c)))) :=
    hr.property_snd (𝟙 (yoneda.obj c))
  -- the open subscheme `b` of `a` on the image of the datum
  obtain ⟨b, i, hi, hrange, huniv⟩ := exists_restrict_bigFppfOver a
    ⟨_, ((BigFppfOver.toScheme B S hS).map q).isOpenMap _
      (IsOpenImmersion.isOpen_range ((BigFppfOver.toScheme B S hS).map
        (hr.rep.snd (𝟙 (yoneda.obj c)))))⟩
  have : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
  obtain ⟨l, hl⟩ := exists_comp_yoneda_map_eq i (pullback.snd f h) fun T x ↦ huniv _
    (range_subset_image_range sq hr.rep hqs (yonedaEquiv.symm x)
      (yonedaEquiv_symm_comp_pullback_snd x))
  have := isLocallyInjective_pullback_snd sq hrmono hqs hqe
  have := Presheaf.isLocallyInjective_of_isLocallyInjective_fac (BigFppfOver.topology B S hS) hl
  have := isLocallySurjective_of_comp_yoneda_map_eq sq hr.rep hopen hqs hqe i hrange hl
  have := isIso_of_isLocallyBijective (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY)
    (BigFppfOver.isSheaf_yoneda_obj B S hS b) l
  rw [← hl]
  exact MorphismProperty.RespectsIso.precomp _ l _
    (presheaf_yoneda_map_of_inverseImage B S hS inferInstance i hi)

/-- **Stacks 03M4, open immersions.** For a morphism of algebraic spaces over `S` the following are
equivalent: it is an open immersion; every base change of it to an object of the site is one; every
base change of it to an affine object of the site is one; its base change along some surjective
étale chart of the target is one; its base changes to the members of some Zariski covering of the
target are open immersions. -/
@[stacks 03M4 "open immersions"]
theorem isOpenImmersion_tfae_of_isAlgebraicSpace
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    List.TFAE [
      IsOpenImmersion B S hS f,
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsOpenImmersion B S hS (pullback.snd f g)),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          IsOpenImmersion B S hS (pullback.snd f g)),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        IsOpenImmersion B S hS (pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor G),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsOpenImmersion B S hS (pullback.snd f (U i).ι))
    ] :=
  isOpenImmersion_tfae B S hS
    (isEffectiveDescentAlongSurjectiveEtale_isOpenImmersion B S hS) hF hG f

end Space

end AlgebraicGeometry

end
