/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiAssembly.lean
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiDatumAssembly.lean
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiTransitionExists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.PullHom
public import SchemeTheory.Descent.Sites.Descent.LocallyRepresentableSheaves

/-!
# Descent data glued from local objects

Let `F` be a pseudofunctor to categories, `D` a descent datum for a family `𝒰` with target `S`, and
`𝒲` a second family with target `S`.  Suppose that the restriction of `D` to each member of `𝒲` is
the canonical descent datum of an object `M a`, and that morphisms between pullbacks of these
objects glue along the base changes of `𝒰`.  Then the objects `M a` form a descent datum for `𝒲`.

## Main definitions

* `CategoryTheory.Pseudofunctor.localTransition`: the transition between two of the objects over an
  object that maps to a member of `𝒰`.
* `CategoryTheory.Pseudofunctor.gluedDatum`: the descent datum for `𝒲`.

## Main results

* `CategoryTheory.Pseudofunctor.exists_pullHom_eq_of_compatible`: morphisms between pullbacks glue.
* `CategoryTheory.Pseudofunctor.pullFunctorGluedDatumIso`: the descent data `D` and `gluedDatum`
  agree on the fibre products of the members of `𝒰` and `𝒲`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Pseudofunctor.LocallyDiscreteOpToCat

universe w₂ w₁

/-- The projection from the base change of a family along `g` to the family, as a morphism of
families over `g`. -/
noncomputable def CategoryTheory.PreZeroHypercover.homOverPullback₁ {C : Type*} [Category C]
    [Limits.HasPullbacks C] {S T : C} (𝒰 : PreZeroHypercover.{w₁} T) (g : S ⟶ T) :
    (𝒰.pullback₁ g).HomOver 𝒰 g where
  s₀ i := i
  h₀ i := pullback.snd g (𝒰.f i)
  w₀ _ := pullback.condition.symm

namespace CategoryTheory.PreZeroHypercover

variable {C : Type*} [Category C] [Limits.HasPullbacks C] {S : C}
  (𝒰 : PreZeroHypercover.{w₁} S) (𝒲 : PreZeroHypercover.{w₂} S)

/-- The family of the fibre products of the members of `𝒲` and `𝒰`. -/
noncomputable abbrev productFamily : PreZeroHypercover.{max w₂ w₁} S :=
  𝒲.bind fun a ↦ 𝒰.pullback₁ (𝒲.f a)

/-- The projections from the fibre products to the members of `𝒰`. -/
noncomputable def productFamilySnd : (productFamily 𝒰 𝒲).HomOver 𝒰 (𝟙 S) where
  s₀ p := p.2
  h₀ p := pullback.snd (𝒲.f p.1) (𝒰.f p.2)
  w₀ _ := by
    rw [Category.comp_id]
    exact pullback.condition.symm

/-- The projections from the fibre products to the members of `𝒲`. -/
noncomputable def productFamilyFst : (productFamily 𝒰 𝒲).HomOver 𝒲 (𝟙 S) where
  s₀ p := p.1
  h₀ p := pullback.fst (𝒲.f p.1) (𝒰.f p.2)
  w₀ _ := (Category.comp_id _).symm

end CategoryTheory.PreZeroHypercover

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Category C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

/-! ### Gluing morphisms between pullbacks -/

section Gluing

variable {V : C} (𝒱 : PreZeroHypercover.{w₁} V)

/-- A morphism between the pullbacks along `g₁` and `g₂` is determined by its pullbacks to the
members of `𝒱` if it is determined by the morphism of descent data. -/
theorem pullHom_ext_of_injective {Z₁ Z₂ : C} {M₁ : F.obj (.mk (op Z₁))} {M₂ : F.obj (.mk (op Z₂))}
    {g₁ : V ⟶ Z₁} {g₂ : V ⟶ Z₂}
    (hM : Function.Injective
      ((F.toDescentData 𝒱.f).map : (pullObj g₁ M₁ ⟶ pullObj g₂ M₂) → _))
    {ψ ψ' : pullObj g₁ M₁ ⟶ pullObj g₂ M₂}
    (h : ∀ k, pullHom ψ (𝒱.f k) (𝒱.f k ≫ g₁) (𝒱.f k ≫ g₂) rfl rfl =
      pullHom ψ' (𝒱.f k) (𝒱.f k ≫ g₁) (𝒱.f k ≫ g₂) rfl rfl) : ψ = ψ' := by
  refine hM (DescentData.hom_ext fun k ↦ ?_)
  refine (map_eq_pullHom' ψ (𝒱.f k) _ _ rfl rfl).trans
    (Eq.trans ?_ (map_eq_pullHom' ψ' (𝒱.f k) _ _ rfl rfl).symm)
  rw [h k]

/-- Let `A ⟶ B` correspond to the morphisms of descent data for the family `𝒱`.  A family of
morphisms between the pullbacks of `A` and `B` to the members comes from a morphism `A ⟶ B` if its
members agree on every common object over the members. -/
theorem exists_map_eq_of_pullHom_compatible
    {A B : F.obj (.mk (op V))} (hAB : Function.Bijective ((F.toDescentData 𝒱.f).map : (A ⟶ B) → _))
    (σ : ∀ i, pullObj (𝒱.f i) A ⟶ pullObj (𝒱.f i) B)
    (hσ : ∀ {Y : C} (y : Y ⟶ V) (i₁ i₂ : 𝒱.I₀) (d₁ : Y ⟶ 𝒱.X i₁) (d₂ : Y ⟶ 𝒱.X i₂)
      (hd₁ : d₁ ≫ 𝒱.f i₁ = y) (hd₂ : d₂ ≫ 𝒱.f i₂ = y),
      pullHom (σ i₁) d₁ y y hd₁ hd₁ = pullHom (σ i₂) d₂ y y hd₂ hd₂) :
    ∃ τ : A ⟶ B, ∀ i,
      (F.map (𝒱.f i).op.toLoc).toFunctor.map τ = σ i := by
  obtain ⟨τ, hτ⟩ := hAB.2
    (DescentData.subtypeCompatibleHomEquiv F 𝒱.f
      ⟨σ, fun i₁ i₂ Z d₁ d₂ _ ↦ hσ Z.hom i₁ i₂ d₁.left d₂.left (Over.w d₁) (Over.w d₂)⟩)
  exact ⟨τ, fun i ↦ congrArg (fun ρ ↦ DescentData.Hom.hom ρ i) hτ⟩

/-- A family of morphisms between the pullbacks along `𝒱.f i ≫ p₁` and `𝒱.f i ≫ p₂` comes from a
morphism between the pullbacks along `p₁` and `p₂` if its members agree on every common object over
the members. -/
theorem exists_pullHom_eq_of_compatible
    {Z₁ Z₂ : C}
    {M₁ : F.obj (.mk (op Z₁))}
    {M₂ : F.obj (.mk (op Z₂))} (p₁ : V ⟶ Z₁) (p₂ : V ⟶ Z₂)
    (hM : Function.Bijective
      ((F.toDescentData 𝒱.f).map : (pullObj p₁ M₁ ⟶ pullObj p₂ M₂) → _))
    (L : ∀ i : 𝒱.I₀, pullObj (𝒱.f i ≫ p₁) M₁ ⟶ pullObj (𝒱.f i ≫ p₂) M₂)
    (hL : ∀ {Y : C} (y : Y ⟶ V) (i₁ i₂ : 𝒱.I₀) (d₁ : Y ⟶ 𝒱.X i₁) (d₂ : Y ⟶ 𝒱.X i₂)
      (hd₁ : d₁ ≫ 𝒱.f i₁ = y) (hd₂ : d₂ ≫ 𝒱.f i₂ = y),
      pullHom (L i₁) d₁ (y ≫ p₁) (y ≫ p₂) (by rw [← Category.assoc, hd₁])
          (by rw [← Category.assoc, hd₁]) =
        pullHom (L i₂) d₂ (y ≫ p₁) (y ≫ p₂) (by rw [← Category.assoc, hd₂])
          (by rw [← Category.assoc, hd₂])) :
    ∃ τ : pullObj p₁ M₁ ⟶ pullObj p₂ M₂, ∀ i : 𝒱.I₀,
      pullHom τ (𝒱.f i) (𝒱.f i ≫ p₁) (𝒱.f i ≫ p₂) rfl rfl = L i := by
  obtain ⟨τ, hτ⟩ := exists_map_eq_of_pullHom_compatible 𝒱 hM
    (fun i ↦ (pullObjComp (𝒱.f i) p₁ (𝒱.f i ≫ p₁) rfl M₁).inv ≫ L i ≫
      (pullObjComp (𝒱.f i) p₂ (𝒱.f i ≫ p₂) rfl M₂).hom)
    (fun y i₁ i₂ d₁ d₂ hd₁ hd₂ ↦ by
      rw [pullHom_pullObjComp_conj p₁ p₂ (𝒱.f i₁) (𝒱.f i₁ ≫ p₁) (𝒱.f i₁ ≫ p₂) rfl rfl (L i₁)
          d₁ y (y ≫ p₁) (y ≫ p₂) hd₁ (by rw [← Category.assoc, hd₁])
          (by rw [← Category.assoc, hd₁]) rfl rfl,
        pullHom_pullObjComp_conj p₁ p₂ (𝒱.f i₂) (𝒱.f i₂ ≫ p₁) (𝒱.f i₂ ≫ p₂) rfl rfl (L i₂)
          d₂ y (y ≫ p₁) (y ≫ p₂) hd₂ (by rw [← Category.assoc, hd₂])
          (by rw [← Category.assoc, hd₂]) rfl rfl,
        hL y i₁ i₂ d₁ d₂ hd₁ hd₂])
  refine ⟨τ, fun i ↦ ?_⟩
  have h₁ : (F.map (𝒱.f i).op.toLoc).toFunctor.map τ =
      (pullObjComp (𝒱.f i) p₁ (𝒱.f i ≫ p₁) rfl M₁).inv ≫ L i ≫
        (pullObjComp (𝒱.f i) p₂ (𝒱.f i ≫ p₂) rfl M₂).hom := hτ i
  rw [map_eq_pullHom' τ (𝒱.f i) (𝒱.f i ≫ p₁) (𝒱.f i ≫ p₂) rfl rfl] at h₁
  simpa only [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] using h₁

end Gluing

variable [HasPullbacks C]

/-! ### The transitions between the local objects -/

section Assembly

variable {S : C} {𝒰 : PreZeroHypercover.{w₁} S} {𝒲 : PreZeroHypercover.{w₂} S}
  (D : F.DescentData 𝒰.f) {M : ∀ a, F.obj (.mk (op (𝒲.X a)))}
  (e : ∀ a, DescentData.ofObj (f := (𝒰.pullback₁ (𝒲.f a)).f) (M a) ≅
    (DescentData.pullFunctor F (f := 𝒰.f) (p := 𝒲.f a) (f' := (𝒰.pullback₁ (𝒲.f a)).f)
      (α := (𝒰.homOverPullback₁ (𝒲.f a)).s₀) (p' := (𝒰.homOverPullback₁ (𝒲.f a)).h₀)
      (𝒰.homOverPullback₁ (𝒲.f a)).w₀).obj D)

/-- The component of `e a` over a member of `𝒰`: the pullbacks of the object on the member `a` of
`𝒲` and of the member `i` of the datum to their fibre product agree. -/
noncomputable def memberIso (a : 𝒲.I₀) (i : 𝒰.I₀) :
    pullObj (pullback.fst (𝒲.f a) (𝒰.f i)) (M a) ≅
      pullObj (pullback.snd (𝒲.f a) (𝒰.f i)) (D.obj i) :=
  DescentData.objIso (e a) i

/-- Over an object with compatible morphisms to a member of `𝒲` and to a member of `𝒰`, the
pullbacks of the object on the former and of the datum on the latter agree. -/
noncomputable def localComparison (a : 𝒲.I₀) (i : 𝒰.I₀) {V : C} (g : V ⟶ 𝒲.X a)
    (c : V ⟶ 𝒰.X i) (h : g ≫ 𝒲.f a = c ≫ 𝒰.f i) :
    pullObj g (M a) ≅ pullObj c (D.obj i) where
  hom := pullHom (memberIso D e a i).hom (pullback.lift g c h) g c
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  inv := pullHom (memberIso D e a i).inv (pullback.lift g c h) c g
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  hom_inv_id := by
    rw [← pullHom_comp (memberIso D e a i).hom (memberIso D e a i).inv (pullback.lift g c h)
      g c g (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _),
      Iso.hom_inv_id]
    exact pullHom_one _ _ _
  inv_hom_id := by
    rw [← pullHom_comp (memberIso D e a i).inv (memberIso D e a i).hom (pullback.lift g c h)
      c g c (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
      Iso.inv_hom_id]
    exact pullHom_one _ _ _

/-- The comparison `localComparison` in terms of any morphism to the fibre product. -/
theorem localComparison_hom_eq (a : 𝒲.I₀) (i : 𝒰.I₀) {V : C} (g : V ⟶ 𝒲.X a)
    (c : V ⟶ 𝒰.X i) (h : g ≫ 𝒲.f a = c ≫ 𝒰.f i) (k : V ⟶ pullback (𝒲.f a) (𝒰.f i))
    (hk₁ : k ≫ pullback.fst (𝒲.f a) (𝒰.f i) = g)
    (hk₂ : k ≫ pullback.snd (𝒲.f a) (𝒰.f i) = c) :
    (localComparison D e a i g c h).hom = pullHom (memberIso D e a i).hom k g c hk₁ hk₂ := by
  obtain rfl : k = pullback.lift g c h :=
    pullback.hom_ext (hk₁.trans (pullback.lift_fst _ _ _).symm)
      (hk₂.trans (pullback.lift_snd _ _ _).symm)
  rfl

/-- The comparison `localComparison` is compatible with pullback. -/
theorem pullHom_localComparison_hom (a : 𝒲.I₀) (i : 𝒰.I₀) {V : C} (g : V ⟶ 𝒲.X a)
    (c : V ⟶ 𝒰.X i) (h : g ≫ 𝒲.f a = c ≫ 𝒰.f i) {V' : C} (m : V' ⟶ V)
    (g' : V' ⟶ 𝒲.X a) (c' : V' ⟶ 𝒰.X i) (hg : m ≫ g = g') (hc : m ≫ c = c')
    (h' : g' ≫ 𝒲.f a = c' ≫ 𝒰.f i) :
    pullHom (localComparison D e a i g c h).hom m g' c' hg hc =
      (localComparison D e a i g' c' h').hom := by
  rw [localComparison_hom_eq D e a i g' c' h' (m ≫ pullback.lift g c h)
      (by rw [Category.assoc, pullback.lift_fst, hg])
      (by rw [Category.assoc, pullback.lift_snd, hc])]
  exact pullHom_pullHom (memberIso D e a i).hom (pullback.lift g c h) g c m g' c'
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hg hc

/-- The inverse of the comparison `localComparison` is compatible with pullback. -/
theorem pullHom_localComparison_inv (a : 𝒲.I₀) (i : 𝒰.I₀) {V : C} (g : V ⟶ 𝒲.X a)
    (c : V ⟶ 𝒰.X i) (h : g ≫ 𝒲.f a = c ≫ 𝒰.f i) {V' : C} (m : V' ⟶ V)
    (g' : V' ⟶ 𝒲.X a) (c' : V' ⟶ 𝒰.X i) (hg : m ≫ g = g') (hc : m ≫ c = c')
    (h' : g' ≫ 𝒲.f a = c' ≫ 𝒰.f i) :
    pullHom (localComparison D e a i g c h).inv m c' g' hc hg =
      (localComparison D e a i g' c' h').inv := by
  rw [← cancel_epi (localComparison D e a i g' c' h').hom, Iso.hom_inv_id,
    ← pullHom_localComparison_hom D e a i g c h m g' c' hg hc h',
    ← pullHom_comp (localComparison D e a i g c h).hom (localComparison D e a i g c h).inv m
      g' c' g' hg hc hg, Iso.hom_inv_id]
  exact pullHom_one _ _ _

/-- The comparisons `localComparison` are compatible with the transitions of the datum. -/
theorem localComparison_hom_comp_hom (a : 𝒲.I₀) {V : C} (g : V ⟶ 𝒲.X a) (q : V ⟶ S)
    (hq : g ≫ 𝒲.f a = q) (i₁ i₂ : 𝒰.I₀) (c₁ : V ⟶ 𝒰.X i₁) (c₂ : V ⟶ 𝒰.X i₂)
    (hc₁ : c₁ ≫ 𝒰.f i₁ = q) (hc₂ : c₂ ≫ 𝒰.f i₂ = q) :
    (localComparison D e a i₁ g c₁ (hq.trans hc₁.symm)).hom ≫ D.hom q c₁ c₂ hc₁ hc₂ =
      (localComparison D e a i₂ g c₂ (hq.trans hc₂.symm)).hom :=
  pullHom_hom_comp_eq (𝒰.homOverPullback₁ (𝒲.f a)) (M a) D (e a).hom g
    (pullback.lift g c₁ (hq.trans hc₁.symm)) (pullback.lift g c₂ (hq.trans hc₂.symm))
    (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) q hq c₁ c₂
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) hc₁ hc₂

/-- The transition between the objects on two members of `𝒲` over an object that maps to a member of
`𝒰`. -/
noncomputable def localTransition (a b : 𝒲.I₀) {V : C} (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) (i : 𝒰.I₀) (c : V ⟶ 𝒰.X i) (h₁ : g₁ ≫ 𝒲.f a = c ≫ 𝒰.f i)
    (h₂ : g₂ ≫ 𝒲.f b = c ≫ 𝒰.f i) : pullObj g₁ (M a) ⟶ pullObj g₂ (M b) :=
  (localComparison D e a i g₁ c h₁).hom ≫ (localComparison D e b i g₂ c h₂).inv

/-- The transition `localTransition` does not depend on the member of `𝒰`. -/
theorem localTransition_eq (a b : 𝒲.I₀) {V : C} (q : V ⟶ S) (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) (hg₁ : g₁ ≫ 𝒲.f a = q) (hg₂ : g₂ ≫ 𝒲.f b = q)
    (i₁ : 𝒰.I₀) (c₁ : V ⟶ 𝒰.X i₁) (hc₁ : c₁ ≫ 𝒰.f i₁ = q)
    (i₂ : 𝒰.I₀) (c₂ : V ⟶ 𝒰.X i₂) (hc₂ : c₂ ≫ 𝒰.f i₂ = q) :
    localTransition D e a b g₁ g₂ i₁ c₁ (hg₁.trans hc₁.symm) (hg₂.trans hc₁.symm) =
      localTransition D e a b g₁ g₂ i₂ c₂ (hg₁.trans hc₂.symm) (hg₂.trans hc₂.symm) := by
  rw [localTransition, localTransition, Iso.comp_inv_eq, Category.assoc,
    ← localComparison_hom_comp_hom D e a g₁ q hg₁ i₂ i₁ c₂ c₁ hc₂ hc₁,
    ← localComparison_hom_comp_hom D e b g₂ q hg₂ i₂ i₁ c₂ c₁ hc₂ hc₁, Iso.inv_hom_id_assoc]

/-- The transitions `localTransition` are compatible with pullback. -/
theorem pullHom_localTransition (a b : 𝒲.I₀) {V : C} (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) (i : 𝒰.I₀) (c : V ⟶ 𝒰.X i) (h₁ : g₁ ≫ 𝒲.f a = c ≫ 𝒰.f i)
    (h₂ : g₂ ≫ 𝒲.f b = c ≫ 𝒰.f i) {V' : C} (m : V' ⟶ V) (g₁' : V' ⟶ 𝒲.X a)
    (g₂' : V' ⟶ 𝒲.X b) (c' : V' ⟶ 𝒰.X i) (hm₁ : m ≫ g₁ = g₁') (hm₂ : m ≫ g₂ = g₂')
    (hmc : m ≫ c = c') (h₁' : g₁' ≫ 𝒲.f a = c' ≫ 𝒰.f i) (h₂' : g₂' ≫ 𝒲.f b = c' ≫ 𝒰.f i) :
    pullHom (localTransition D e a b g₁ g₂ i c h₁ h₂) m g₁' g₂' hm₁ hm₂ =
      localTransition D e a b g₁' g₂' i c' h₁' h₂' := by
  rw [localTransition, localTransition,
    pullHom_comp (localComparison D e a i g₁ c h₁).hom (localComparison D e b i g₂ c h₂).inv m
      g₁' c' g₂' hm₁ hmc hm₂,
    pullHom_localComparison_hom D e a i g₁ c h₁ m g₁' c' hm₁ hmc h₁',
    pullHom_localComparison_inv D e b i g₂ c h₂ m g₂' c' hm₂ hmc h₂']

/-! ### The transitions over an arbitrary object -/

variable (hM : ∀ (a b : 𝒲.I₀) {V : C} (q : V ⟶ S) (g₁ : V ⟶ 𝒲.X a) (g₂ : V ⟶ 𝒲.X b),
  Function.Bijective ((F.toDescentData (𝒰.pullback₁ q).f).map :
    (pullObj g₁ (M a) ⟶ pullObj g₂ (M b)) → _))

include hM in
/-- A morphism between the pullbacks of two of the objects to an object over `S` is determined by
its pullbacks to the base change of `𝒰`. -/
theorem transition_ext (a b : 𝒲.I₀) {V : C} (q : V ⟶ S) (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) {τ τ' : pullObj g₁ (M a) ⟶ pullObj g₂ (M b)}
    (h : ∀ i : 𝒰.I₀,
      pullHom τ (pullback.fst q (𝒰.f i)) (pullback.fst q (𝒰.f i) ≫ g₁)
          (pullback.fst q (𝒰.f i) ≫ g₂) rfl rfl =
        pullHom τ' (pullback.fst q (𝒰.f i)) (pullback.fst q (𝒰.f i) ≫ g₁)
          (pullback.fst q (𝒰.f i) ≫ g₂) rfl rfl) : τ = τ' :=
  pullHom_ext_of_injective (𝒰.pullback₁ q) (hM a b q g₁ g₂).1 h

include hM in
/-- Over an object over `S` with morphisms to two members of `𝒲` there is a morphism between the
pullbacks of the objects whose pullback along every morphism from an object over a member of `𝒰` is
the transition `localTransition`. -/
theorem exists_transition (a b : 𝒲.I₀) {V : C} (q : V ⟶ S) (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) (hg₁ : g₁ ≫ 𝒲.f a = q) (hg₂ : g₂ ≫ 𝒲.f b = q) :
    ∃ τ : pullObj g₁ (M a) ⟶ pullObj g₂ (M b),
      ∀ {W : C} (m : W ⟶ V) (i : 𝒰.I₀) (c : W ⟶ 𝒰.X i) (m₁ : W ⟶ 𝒲.X a)
        (m₂ : W ⟶ 𝒲.X b) (hm₁ : m ≫ g₁ = m₁) (hm₂ : m ≫ g₂ = m₂)
        (h₁ : m₁ ≫ 𝒲.f a = c ≫ 𝒰.f i) (h₂ : m₂ ≫ 𝒲.f b = c ≫ 𝒰.f i),
        pullHom τ m m₁ m₂ hm₁ hm₂ = localTransition D e a b m₁ m₂ i c h₁ h₂ := by
  have hfst (i : 𝒰.I₀) : pullback.fst q (𝒰.f i) ≫ q = pullback.snd q (𝒰.f i) ≫ 𝒰.f i :=
    pullback.condition
  have hq₁ {Y : C} (y : Y ⟶ V) : (y ≫ g₁) ≫ 𝒲.f a = y ≫ q := by rw [Category.assoc, hg₁]
  have hq₂ {Y : C} (y : Y ⟶ V) : (y ≫ g₂) ≫ 𝒲.f b = y ≫ q := by rw [Category.assoc, hg₂]
  have hd {Y : C} (y : Y ⟶ V) (i : 𝒰.I₀) (d : Y ⟶ pullback q (𝒰.f i))
      (hd : d ≫ pullback.fst q (𝒰.f i) = y) :
      (d ≫ pullback.snd q (𝒰.f i)) ≫ 𝒰.f i = y ≫ q := by
    rw [Category.assoc, ← hfst, ← Category.assoc, hd]
  obtain ⟨τ, hτ⟩ := exists_pullHom_eq_of_compatible (𝒰.pullback₁ q)
    g₁ g₂ (hM a b q g₁ g₂)
    (fun i : 𝒰.I₀ ↦ localTransition D e a b (pullback.fst q (𝒰.f i) ≫ g₁)
      (pullback.fst q (𝒰.f i) ≫ g₂) i (pullback.snd q (𝒰.f i))
      ((hq₁ _).trans (hfst i)) ((hq₂ _).trans (hfst i)))
    (fun y (i₁ i₂ : 𝒰.I₀) d₁ d₂ hd₁ hd₂ ↦ by
      refine (pullHom_localTransition D e a b _ _ i₁ _ _ _ d₁ _ _ _ _ _ rfl
        ((hq₁ y).trans (hd y i₁ d₁ hd₁).symm) ((hq₂ y).trans (hd y i₁ d₁ hd₁).symm)).trans
        (Eq.trans ?_ (pullHom_localTransition D e a b _ _ i₂ _ _ _ d₂ _ _ _ _ _ rfl
        ((hq₁ y).trans (hd y i₂ d₂ hd₂).symm) ((hq₂ y).trans (hd y i₂ d₂ hd₂).symm)).symm)
      exact localTransition_eq D e a b (y ≫ q) _ _ (hq₁ y) (hq₂ y) i₁ _ (hd y i₁ d₁ hd₁) i₂ _
        (hd y i₂ d₂ hd₂))
  refine ⟨τ, fun {W} m i c m₁ m₂ hm₁ hm₂ h₁ h₂ ↦ ?_⟩
  subst hm₁ hm₂
  have hl : pullback.lift m c ((hq₁ m).symm.trans h₁) ≫ pullback.fst q (𝒰.f i) = m :=
    pullback.lift_fst _ _ _
  rw [pullHom_congr_mor τ hl.symm _ _ rfl rfl (by rw [hl]) (by rw [hl]),
    ← pullHom_pullHom τ (pullback.fst q (𝒰.f i)) _ _ _ _ _ rfl rfl
      (by rw [← Category.assoc, hl]) (by rw [← Category.assoc, hl])]
  refine (congrArg (fun ψ ↦ pullHom ψ _ _ _ _ _) (hτ i)).trans ?_
  exact pullHom_localTransition D e a b _ _ i _ _ _ _ _ _ c _ _ (pullback.lift_snd _ _ _) _ _

/-- The transition between the pullbacks of two of the objects to an object over `S`. -/
noncomputable def transition (a b : 𝒲.I₀) {V : C} (q : V ⟶ S) (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) (hg₁ : g₁ ≫ 𝒲.f a = q) (hg₂ : g₂ ≫ 𝒲.f b = q) :
    pullObj g₁ (M a) ⟶ pullObj g₂ (M b) :=
  (exists_transition D e hM a b q g₁ g₂ hg₁ hg₂).choose

/-- The pullback of `transition` along a morphism from an object over a member of `𝒰` is
`localTransition`. -/
theorem pullHom_transition (a b : 𝒲.I₀) {V : C} (q : V ⟶ S) (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) (hg₁ : g₁ ≫ 𝒲.f a = q) (hg₂ : g₂ ≫ 𝒲.f b = q)
    {W : C} (m : W ⟶ V) (i : 𝒰.I₀) (c : W ⟶ 𝒰.X i) (m₁ : W ⟶ 𝒲.X a)
    (m₂ : W ⟶ 𝒲.X b) (hm₁ : m ≫ g₁ = m₁) (hm₂ : m ≫ g₂ = m₂)
    (h₁ : m₁ ≫ 𝒲.f a = c ≫ 𝒰.f i) (h₂ : m₂ ≫ 𝒲.f b = c ≫ 𝒰.f i) :
    pullHom (transition D e hM a b q g₁ g₂ hg₁ hg₂) m m₁ m₂ hm₁ hm₂ =
      localTransition D e a b m₁ m₂ i c h₁ h₂ :=
  (exists_transition D e hM a b q g₁ g₂ hg₁ hg₂).choose_spec m i c m₁ m₂ hm₁ hm₂ h₁ h₂

/-- The pullback of `transition` to the base change of a member of `𝒰`. -/
private theorem pullHom_transition_fst (a b : 𝒲.I₀) {V : C} (q : V ⟶ S)
    (g₁ : V ⟶ 𝒲.X a) (g₂ : V ⟶ 𝒲.X b) (hg₁ : g₁ ≫ 𝒲.f a = q) (hg₂ : g₂ ≫ 𝒲.f b = q)
    (i : 𝒰.I₀) :
    pullHom (transition D e hM a b q g₁ g₂ hg₁ hg₂) (pullback.fst q (𝒰.f i))
        (pullback.fst q (𝒰.f i) ≫ g₁) (pullback.fst q (𝒰.f i) ≫ g₂) rfl rfl =
      localTransition D e a b (pullback.fst q (𝒰.f i) ≫ g₁) (pullback.fst q (𝒰.f i) ≫ g₂) i
        (pullback.snd q (𝒰.f i)) (by rw [Category.assoc, hg₁, pullback.condition])
        (by rw [Category.assoc, hg₂, pullback.condition]) :=
  pullHom_transition D e hM a b q g₁ g₂ hg₁ hg₂ _ i _ _ _ rfl rfl _ _

/-- The transitions `transition` are compatible with pullback. -/
theorem pullHom_transition_eq (a b : 𝒲.I₀) {V' V : C} (g : V' ⟶ V) (q : V ⟶ S)
    (q' : V' ⟶ S) (g₁ : V ⟶ 𝒲.X a) (g₂ : V ⟶ 𝒲.X b)
    (hg₁ : g₁ ≫ 𝒲.f a = q) (hg₂ : g₂ ≫ 𝒲.f b = q) (g₁' : V' ⟶ 𝒲.X a) (g₂' : V' ⟶ 𝒲.X b)
    (hgg₁ : g ≫ g₁ = g₁') (hgg₂ : g ≫ g₂ = g₂') (hg₁' : g₁' ≫ 𝒲.f a = q')
    (hg₂' : g₂' ≫ 𝒲.f b = q') :
    pullHom (transition D e hM a b q g₁ g₂ hg₁ hg₂) g g₁' g₂' hgg₁ hgg₂ =
      transition D e hM a b q' g₁' g₂' hg₁' hg₂' := by
  refine transition_ext hM a b q' g₁' g₂' fun i ↦ ?_
  rw [pullHom_pullHom (transition D e hM a b q g₁ g₂ hg₁ hg₂) g g₁' g₂'
      (pullback.fst q' (𝒰.f i)) (pullback.fst q' (𝒰.f i) ≫ g₁')
      (pullback.fst q' (𝒰.f i) ≫ g₂') hgg₁ hgg₂ rfl rfl,
    pullHom_transition_fst D e hM a b q' g₁' g₂' hg₁' hg₂' i]
  exact pullHom_transition D e hM a b q g₁ g₂ hg₁ hg₂ _ i _ _ _ _ _ _ _

/-- The transition from a object to itself at one morphism is the identity. -/
theorem transition_self (a : 𝒲.I₀) {V : C} (q : V ⟶ S) (g : V ⟶ 𝒲.X a)
    (hg : g ≫ 𝒲.f a = q) : transition D e hM a a q g g hg hg = 𝟙 _ := by
  refine transition_ext hM a a q g g fun i ↦ ?_
  rw [pullHom_transition_fst D e hM a a q g g hg hg i, localTransition, Iso.hom_inv_id]
  exact (pullHom_one (pullback.fst q (𝒰.f i)) (pullback.fst q (𝒰.f i) ≫ g) rfl).symm

/-- The cocycle condition for the transitions `transition`. -/
theorem transition_comp (a b d : 𝒲.I₀) {V : C} (q : V ⟶ S) (g₁ : V ⟶ 𝒲.X a)
    (g₂ : V ⟶ 𝒲.X b) (g₃ : V ⟶ 𝒲.X d) (hg₁ : g₁ ≫ 𝒲.f a = q) (hg₂ : g₂ ≫ 𝒲.f b = q)
    (hg₃ : g₃ ≫ 𝒲.f d = q) :
    transition D e hM a b q g₁ g₂ hg₁ hg₂ ≫ transition D e hM b d q g₂ g₃ hg₂ hg₃ =
      transition D e hM a d q g₁ g₃ hg₁ hg₃ := by
  refine transition_ext hM a d q g₁ g₃ fun i ↦ ?_
  rw [pullHom_comp (transition D e hM a b q g₁ g₂ hg₁ hg₂)
      (transition D e hM b d q g₂ g₃ hg₂ hg₃) (pullback.fst q (𝒰.f i))
      (pullback.fst q (𝒰.f i) ≫ g₁) (pullback.fst q (𝒰.f i) ≫ g₂)
      (pullback.fst q (𝒰.f i) ≫ g₃) rfl rfl rfl,
    pullHom_transition_fst D e hM a b q g₁ g₂ hg₁ hg₂ i,
    pullHom_transition_fst D e hM b d q g₂ g₃ hg₂ hg₃ i,
    pullHom_transition_fst D e hM a d q g₁ g₃ hg₁ hg₃ i]
  simp only [localTransition, Category.assoc, Iso.inv_hom_id_assoc]

/-! ### The glued descent datum -/

/-- The descent datum for `𝒲` with the objects `M a` and the transitions `transition`. -/
noncomputable def gluedDatum : F.DescentData 𝒲.f where
  obj a := M a
  hom _ q a₁ a₂ g₁ g₂ hg₁ hg₂ := transition D e hM a₁ a₂ q g₁ g₂ hg₁ hg₂
  pullHom_hom _ _ g q q' _ a₁ a₂ g₁ g₂ hg₁ hg₂ g₁' g₂' hgg₁ hgg₂ :=
    pullHom_transition_eq D e hM a₁ a₂ g q q' g₁ g₂ hg₁ hg₂ g₁' g₂' hgg₁ hgg₂ _ _
  hom_self _ q a g hg := transition_self D e hM a q g hg
  hom_comp _ q a₁ a₂ a₃ g₁ g₂ g₃ hg₁ hg₂ hg₃ :=
    transition_comp D e hM a₁ a₂ a₃ q g₁ g₂ g₃ hg₁ hg₂ hg₃

/-- The isomorphisms `memberIso` are compatible with the transitions of `D` and `transition`. -/
theorem pullHom_memberIso_comp (a₁ a₂ : 𝒲.I₀) (i₁ i₂ : 𝒰.I₀) {Y : C} (y : Y ⟶ S)
    (d₁ : Y ⟶ pullback (𝒲.f a₁) (𝒰.f i₁)) (d₂ : Y ⟶ pullback (𝒲.f a₂) (𝒰.f i₂))
    (b₁ : Y ⟶ 𝒲.X a₁) (b₂ : Y ⟶ 𝒲.X a₂) (c₁ : Y ⟶ 𝒰.X i₁) (c₂ : Y ⟶ 𝒰.X i₂)
    (hd₁ : d₁ ≫ pullback.fst (𝒲.f a₁) (𝒰.f i₁) = b₁)
    (hd₂ : d₂ ≫ pullback.fst (𝒲.f a₂) (𝒰.f i₂) = b₂)
    (he₁ : d₁ ≫ pullback.snd (𝒲.f a₁) (𝒰.f i₁) = c₁)
    (he₂ : d₂ ≫ pullback.snd (𝒲.f a₂) (𝒰.f i₂) = c₂)
    (hb₁ : b₁ ≫ 𝒲.f a₁ = y) (hb₂ : b₂ ≫ 𝒲.f a₂ = y)
    (hc₁ : c₁ ≫ 𝒰.f i₁ = y) (hc₂ : c₂ ≫ 𝒰.f i₂ = y) :
    pullHom (memberIso D e a₁ i₁).hom d₁ b₁ c₁ hd₁ he₁ ≫ D.hom y c₁ c₂ hc₁ hc₂ =
      transition D e hM a₁ a₂ y b₁ b₂ hb₁ hb₂ ≫
        pullHom (memberIso D e a₂ i₂).hom d₂ b₂ c₂ hd₂ he₂ := by
  rw [← localComparison_hom_eq D e a₁ i₁ b₁ c₁ (hb₁.trans hc₁.symm) d₁ hd₁ he₁,
    ← localComparison_hom_eq D e a₂ i₂ b₂ c₂ (hb₂.trans hc₂.symm) d₂ hd₂ he₂,
    localComparison_hom_comp_hom D e a₁ b₁ y hb₁ i₁ i₂ c₁ c₂ hc₁ hc₂,
    ← pullHom_id (transition D e hM a₁ a₂ y b₁ b₂ hb₁ hb₂),
    pullHom_transition D e hM a₁ a₂ y b₁ b₂ hb₁ hb₂ (𝟙 Y) i₂ c₂ b₁ b₂ (Category.id_comp _)
      (Category.id_comp _) (hb₁.trans hc₂.symm) (hb₂.trans hc₂.symm),
    localTransition, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The glued descent datum for `𝒲` and the datum for `𝒰` agree on the fibre products. -/
noncomputable def pullFunctorGluedDatumIso :
    (DescentData.pullFunctor F (PreZeroHypercover.productFamilyFst 𝒰 𝒲).w₀).obj
        (gluedDatum D e hM) ≅
      (DescentData.pullFunctor F (PreZeroHypercover.productFamilySnd 𝒰 𝒲).w₀).obj D := by
  refine DescentData.isoMk (fun p ↦ memberIso D e p.1 p.2) ?_
  intro Y y p₁ p₂ d₁ d₂ hd₁ hd₂
  have hc (p : Σ _ : 𝒲.I₀, 𝒰.I₀) (d : Y ⟶ pullback (𝒲.f p.1) (𝒰.f p.2))
      (hd : (d ≫ pullback.fst (𝒲.f p.1) (𝒰.f p.2)) ≫ 𝒲.f p.1 = y) :
      (d ≫ pullback.snd (𝒲.f p.1) (𝒰.f p.2)) ≫ 𝒰.f p.2 = y := by
    rwa [Category.assoc, ← pullback.condition, ← Category.assoc]
  have hb₁ := (Category.assoc _ _ _).trans hd₁
  have hb₂ := (Category.assoc _ _ _).trans hd₂
  exact hom_comm_of_pullHom_comm (PreZeroHypercover.productFamilyFst 𝒰 𝒲)
    (PreZeroHypercover.productFamilySnd 𝒰 𝒲)
    (gluedDatum D e hM) D (fun p ↦ (memberIso D e p.1 p.2).hom) y d₁ d₂ hd₁ hd₂
    y (Category.comp_id y) y (Category.comp_id y) _ _ rfl rfl hb₁ hb₂ _ _ rfl rfl
    (hc p₁ d₁ hb₁) (hc p₂ d₂ hb₂)
    (pullHom_memberIso_comp D e hM p₁.1 p₂.1 p₁.2 p₂.2 y d₁ d₂ _ _ _ _ rfl rfl rfl rfl
      hb₁ hb₂ (hc p₁ d₁ hb₁) (hc p₂ d₂ hb₂))

end Assembly

end CategoryTheory.Pseudofunctor

end
