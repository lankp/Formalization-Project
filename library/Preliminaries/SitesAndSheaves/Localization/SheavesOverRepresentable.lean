/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/SheavesOverRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproducts

/-!
# Sheaves on a localized site as sheaves over a representable sheaf

Let `(C, J)` be a site and `U` an object of `C`. The category of sheaves on `C/U` is equivalent to
the category of sheaves on `C` over `h_U^#`.

## Main definitions

* `CategoryTheory.OverShriek.fiber`: for `φ : F ⟶ A` and `ρ : h_U ⟶ A`, the presheaf on `C/U` with
  sections over `a : X ⟶ U` the `s` in `F(X)` with `φ(s) = ρ(a)`.
* `CategoryTheory.OverShriek.presheafEquivalence`: the equivalence of presheaves on `C/U` with
  presheaves over `h_U`.
* `CategoryTheory.OverShriek.sheafFunctorToOver`: the functor `Sh(C/U) ⥤ Sh(C)/h_U^#`.
* `CategoryTheory.OverShriek.sheafFunctorToOverForgetIso`: its underlying sheaf is `j_!`.

## Main results

* `CategoryTheory.OverShriek.isSheaf_fiber`: the fibre is a sheaf if `F` is a sheaf and `A` is
  separated on `C/U`.
* `CategoryTheory.OverShriek.isEquivalence_sheafFunctorToOver`: `Sh(C/U) ⥤ Sh(C)/h_U^#` is an
  equivalence.

## References

* [Stacks Project, Tag 00Y1](https://stacks.math.columbia.edu/tag/00Y1)
* [Stacks Project, Tag 03CD](https://stacks.math.columbia.edu/tag/03CD)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U : C} {A : Cᵒᵖ ⥤ Type v}

/-- The fibre of `φ : F ⟶ A` over `ρ : h_U ⟶ A`, a presheaf on `C/U`: its sections over `a : X ⟶ U`
are the `s` in `F(X)` with `φ(s) = ρ(a)`. -/
def fiber (ρ : yoneda.obj U ⟶ A) {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A) : (Over U)ᵒᵖ ⥤ Type v where
  obj W := {s : F.obj (op W.unop.left) //
    φ.app (op W.unop.left) s = ρ.app (op W.unop.left) W.unop.hom}
  map {W W'} g := ↾fun s ↦ ⟨F.map g.unop.left.op s.1, by
    rw [NatTrans.naturality_apply φ g.unop.left.op s.1, s.2,
      ← NatTrans.naturality_apply ρ g.unop.left.op W.unop.hom]
    exact congrArg _ (Over.w g.unop)⟩
  map_id _ := by ext s; simp
  map_comp f g := by
    ext s
    exact F.map_comp_apply f.unop.left.op g.unop.left.op s.1

/-- The inclusion of the fibre in the restriction of `F` to `C/U`. -/
def fiberι (ρ : yoneda.obj U ⟶ A) {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A) :
    fiber ρ φ ⟶ (Over.forget U).op ⋙ F where
  app := fun _ ↦ ↾fun s ↦ s.1
  naturality _ _ _ := rfl

/-- The morphism of fibres that a morphism of presheaves over `A` induces. -/
def fiberMap (ρ : yoneda.obj U ⟶ A) {T T' : Over A} (f : T ⟶ T') :
    fiber ρ T.hom ⟶ fiber ρ T'.hom where
  app W := ↾fun s ↦ ⟨f.left.app (op W.unop.left) s.1, by
    rw [← NatTrans.comp_app_apply, Over.w f, s.2]⟩
  naturality {W W'} g := by
    ext s
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply f.left g.unop.left.op s.1

/-- The fibre over `ρ : h_U ⟶ A` as a functor from presheaves over `A` to presheaves on `C/U`. -/
@[sga "3 I 1.4" "more general"]
def fiberFunctor (ρ : yoneda.obj U ⟶ A) : Over A ⥤ ((Over U)ᵒᵖ ⥤ Type v) where
  obj T := fiber ρ T.hom
  map f := fiberMap ρ f
  map_id _ := by ext W s; rfl
  map_comp f g := by ext W s; rfl

/-- If the restriction of `F` to `C/U` is a sheaf and that of `A` is separated, then the fibre of `φ
: F ⟶ A` is a sheaf. -/
lemma isSheaf_fiber {K : GrothendieckTopology (Over U)} (ρ : yoneda.obj U ⟶ A)
    {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A)
    (hF : Presieve.IsSheaf K ((Over.forget U).op ⋙ F))
    (hA : Presieve.IsSeparated K ((Over.forget U).op ⋙ A)) :
    Presieve.IsSheaf K (fiber ρ φ) := by
  intro W S hS x hx
  obtain ⟨t, ht, htu⟩ := hF S hS (x.map (fiberι ρ φ)) (hx.map _)
  have hmem : φ.app (op W.left) t = ρ.app (op W.left) W.hom := by
    refine (hA S hS).ext (fun {Y} {f} hf ↦ ?_)
    simp only [Functor.comp_map, Functor.op_map, Over.forget_map, Quiver.Hom.unop_op]
    rw [← NatTrans.naturality_apply φ f.left.op t, ← NatTrans.naturality_apply ρ f.left.op W.hom]
    simp only [yoneda_obj_map, TypeCat.ofHom_apply, Quiver.Hom.unop_op]
    rw [Over.w f, show F.map f.left.op t = (x f hf).1 from ht f hf]
    exact (x f hf).2
  refine ⟨⟨t, hmem⟩, fun {Y} f hf ↦ Subtype.ext (ht f hf), fun y hy ↦ Subtype.ext ?_⟩
  exact htu y.1 (fun {Y} f hf ↦ congrArg Subtype.val (hy f hf))

/-- The morphism from the coproduct presheaf of `G` to `h_U` that sends a section to its morphism to
`U`. -/
def presheafToYoneda (G : (Over U)ᵒᵖ ⥤ Type v) : presheaf G ⟶ yoneda.obj U where
  app := fun _ ↦ ↾fun p ↦ p.1
  naturality _ _ _ := rfl

/-- The coproduct presheaf as a functor from presheaves on `C/U` to presheaves over `h_U`. -/
def presheafFunctorToOver : ((Over U)ᵒᵖ ⥤ Type v) ⥤ Over (yoneda.obj U) :=
  (presheafFunctor (U := U)).toOver (yoneda.obj U) presheafToYoneda
    (fun {_ _} _ ↦ by ext _ _; rfl)

/-- The sections of `G` over `a : X ⟶ U` are the sections over `X` of the coproduct presheaf in the
summand of `a`. -/
def presheafUnitEquiv (G : (Over U)ᵒᵖ ⥤ Type v) (W : (Over U)ᵒᵖ) :
    G.obj W ≃ (fiber (𝟙 (yoneda.obj U)) (presheafToYoneda G)).obj W :=
  (Equiv.sigmaSubtype (β := fun ψ : W.unop.left ⟶ U ↦ G.obj (op (Over.mk ψ))) W.unop.hom).symm

/-- The sections of a presheaf over `h_U` are the disjoint union of its fibres. -/
def presheafCounitEquiv (T : Over (yoneda.obj U)) (V : Cᵒᵖ) :
    (presheaf (fiber (𝟙 (yoneda.obj U)) T.hom)).obj V ≃ T.left.obj V :=
  Equiv.sigmaFiberEquiv (fun s ↦ T.hom.app V s)

/-- A presheaf `G` on `C/U` is the fibre of its coproduct presheaf over `h_U`. -/
def presheafUnitIsoApp (G : (Over U)ᵒᵖ ⥤ Type v) :
    G ≅ fiber (𝟙 (yoneda.obj U)) (presheafToYoneda G) :=
  NatIso.ofComponents (fun W ↦ (presheafUnitEquiv G W).toIso) (fun {W W'} g ↦ by
    ext s
    refine Subtype.ext ?_
    exact (sigmaMk_eq G s (Over.homMk g.unop.left rfl :
      Over.mk (g.unop.left ≫ W.unop.hom) ⟶ Over.mk W.unop.hom) g.unop rfl).symm)

/-- The unit of the equivalence of presheaves on `C/U` with presheaves over `h_U`. -/
def presheafUnitIso :
    𝟭 ((Over U)ᵒᵖ ⥤ Type v) ≅ presheafFunctorToOver ⋙ fiberFunctor (𝟙 (yoneda.obj U)) :=
  NatIso.ofComponents presheafUnitIsoApp (fun _ ↦ by ext W s; refine Subtype.ext ?_; rfl)

/-- The counit of the equivalence of presheaves on `C/U` with presheaves over `h_U`. -/
def presheafCounitIso :
    fiberFunctor (𝟙 (yoneda.obj U)) ⋙ presheafFunctorToOver ≅ 𝟭 (Over (yoneda.obj U)) :=
  NatIso.ofComponents
    (fun T ↦ Over.isoMk (NatIso.ofComponents (fun V ↦ (presheafCounitEquiv T V).toIso)
        (fun _ ↦ by ext p; rfl)) (by ext V p; exact p.2.property))
    (fun _ ↦ by ext V p; rfl)

/-- The category of presheaves on `C/U` is equivalent to the category of presheaves over `h_U`, by
the coproduct presheaf and the fibre. -/
def presheafEquivalence : ((Over U)ᵒᵖ ⥤ Type v) ≌ Over (yoneda.obj U) where
  functor := presheafFunctorToOver
  inverse := fiberFunctor (𝟙 (yoneda.obj U))
  unitIso := presheafUnitIso
  counitIso := presheafCounitIso
  functor_unitIso_comp _ := by ext V p; rfl

/-- The morphism to `F` from the coproduct presheaf of the fibre of `φ : F ⟶ A`. -/
def fiberCoproductToBase (ρ : yoneda.obj U ⟶ A) {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A) :
    presheaf (fiber ρ φ) ⟶ F where
  app := fun _ ↦ ↾fun p ↦ p.2.val
  naturality _ _ _ := rfl

/-- The square of the coproduct presheaf of the fibre, `F`, `h_U` and `A` commutes. -/
lemma fiberCoproductToBase_comp (ρ : yoneda.obj U ⟶ A) {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A) :
    fiberCoproductToBase ρ φ ≫ φ = presheafToYoneda (fiber ρ φ) ≫ ρ := by
  ext V p
  exact p.2.property

/-- A section of the coproduct presheaf of the fibre is determined by its morphism to `U` and its
section of `F`. -/
lemma presheaf_fiber_ext {ρ : yoneda.obj U ⟶ A} {F : Cᵒᵖ ⥤ Type v} {φ : F ⟶ A} {V : Cᵒᵖ}
    {p q : (presheaf (fiber ρ φ)).obj V} (h₁ : p.1 = q.1)
    (h₂ : (p.2.val : F.obj V) = q.2.val) : p = q :=
  Sigma.subtype_ext h₁ h₂

/-- If `ρ` is locally surjective, then so is the morphism from the coproduct presheaf of the fibre
to `F`. -/
instance isLocallySurjective_fiberCoproductToBase (J : GrothendieckTopology C)
    (ρ : yoneda.obj U ⟶ A) {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A) [Presheaf.IsLocallySurjective J ρ] :
    Presheaf.IsLocallySurjective J (fiberCoproductToBase ρ φ) where
  imageSieve_mem {X} s := by
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J ρ (φ.app (op X) s))
    rintro V g ⟨a, ha⟩
    exact ⟨⟨a, F.map g.op s, (NatTrans.naturality_apply φ g.op s).trans ha.symm⟩, rfl⟩

/-- If `ρ` is locally injective, then so is the morphism from the coproduct presheaf of the fibre to
`F`. -/
instance isLocallyInjective_fiberCoproductToBase (J : GrothendieckTopology C)
    (ρ : yoneda.obj U ⟶ A) {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A) [Presheaf.IsLocallyInjective J ρ] :
    Presheaf.IsLocallyInjective J (fiberCoproductToBase ρ φ) where
  equalizerSieve_mem {X} p q h := by
    have h' : (p.2.val : F.obj X) = q.2.val := h
    have hpq : ρ.app X p.1 = ρ.app X q.1 :=
      (p.2.property.symm.trans (congrArg (φ.app X) h')).trans q.2.property
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J ρ p.1 q.1 hpq)
    intro V g hg
    exact presheaf_fiber_ext hg (congrArg (F.map g.op) h')

noncomputable section

variable (J : GrothendieckTopology C) [HasWeakSheafify J (Type v)]

/-- Let `F` be a sheaf, `κ : P ⟶ F`, `γ : P ⟶ Q` and `ψ : F ⟶ Q^#` with `κ ≫ ψ` the composite of `γ`
and `Q ⟶ Q^#`. Then the morphism `P^# ⟶ F` of `κ` followed by `ψ` is `γ^#`. -/
lemma presheafToSheaf_map_comp_counit {P Q : Cᵒᵖ ⥤ Type v} {F : Sheaf J (Type v)}
    (κ : P ⟶ F.obj) (γ : P ⟶ Q) (ψ : F ⟶ (presheafToSheaf J (Type v)).obj Q)
    (h : κ ≫ ψ.hom = γ ≫ toSheafify J Q) :
    ((presheafToSheaf J (Type v)).map κ ≫
        (sheafificationAdjunction J (Type v)).counit.app F) ≫ ψ =
      (presheafToSheaf J (Type v)).map γ := by
  refine Sheaf.hom_ext (sheafify_hom_ext J _ _
    ((presheafToSheaf J (Type v)).obj Q).property ?_)
  have e : ∀ {X Y : Cᵒᵖ ⥤ Type v} (f : X ⟶ Y),
      toSheafify J X ≫ sheafifyMap J f = f ≫ toSheafify J Y :=
    fun f ↦ (toSheafify_naturality J f).symm
  change toSheafify J P ≫ (sheafifyMap J κ ≫
    ((sheafificationAdjunction J (Type v)).counit.app F).hom) ≫ ψ.hom =
      toSheafify J P ≫ sheafifyMap J γ
  rw [e γ, ← h, ← Category.assoc, ← Category.assoc, e κ]
  simp

/-- The functor `Sh(C/U) ⥤ Sh(C)/h_U^#` that sends a sheaf to the sheaf associated to its coproduct
presheaf. -/
def sheafFunctorToOver :
    Sheaf (J.over U) (Type v) ⥤ Over ((presheafToSheaf J (Type v)).obj (yoneda.obj U)) :=
  sheafToPresheaf (J.over U) (Type v) ⋙ presheafFunctorToOver ⋙
    Over.post (presheafToSheaf J (Type v))

/-- The presheaf on `C/U` of a sheaf `F` over `h_U^#`: the fibre of `F ⟶ h_U^#` over `h_U ⟶ h_U^#`.
-/
def sheafFiberUnderlying :
    Over ((presheafToSheaf J (Type v)).obj (yoneda.obj U)) ⥤ ((Over U)ᵒᵖ ⥤ Type v) :=
  Over.post (sheafToPresheaf J (Type v)) ⋙ fiberFunctor (toSheafify J (yoneda.obj U))

/-- The fibre of a sheaf over `h_U^#` is a sheaf on `C/U`. -/
lemma isSheaf_sheafFiberUnderlying
    (T : Over ((presheafToSheaf J (Type v)).obj (yoneda.obj U))) :
    Presheaf.IsSheaf (J.over U) ((sheafFiberUnderlying (U := U) J).obj T) := by
  rw [isSheaf_iff_isSheaf_of_type]
  refine isSheaf_fiber _ _ ((isSheaf_iff_isSheaf_of_type _ _).1 (T.left.over U).property) ?_
  exact ((isSheaf_iff_isSheaf_of_type _ _).1
    (((presheafToSheaf J (Type v)).obj (yoneda.obj U)).over U).property).isSeparated

/-- The functor `Sh(C)/h_U^# ⥤ Sh(C/U)` that sends a sheaf over `h_U^#` to its fibre. -/
def sheafFiberFunctor :
    Over ((presheafToSheaf J (Type v)).obj (yoneda.obj U)) ⥤ Sheaf (J.over U) (Type v) :=
  ObjectProperty.lift _ (sheafFiberUnderlying J) (isSheaf_sheafFiberUnderlying J)

variable [J.WEqualsLocallyBijective (Type v)]

/-- If `ρ` is locally bijective, then `F` and the coproduct presheaf of the fibre have the same
associated sheaf. -/
lemma isIso_map_fiberCoproductToBase (ρ : yoneda.obj U ⟶ A) {F : Cᵒᵖ ⥤ Type v} (φ : F ⟶ A)
    [Presheaf.IsLocallySurjective J ρ] [Presheaf.IsLocallyInjective J ρ] :
    IsIso ((presheafToSheaf J (Type v)).map (fiberCoproductToBase ρ φ)) :=
  (J.W_iff _).1 (J.W_of_isLocallyBijective _)

/-- A sheaf over `h_U^#` is the image under `Sh(C/U) ⥤ Sh(C)/h_U^#` of its fibre. -/
def sheafFunctorToOverObjIso (T : Over ((presheafToSheaf J (Type v)).obj (yoneda.obj U))) :
    (sheafFunctorToOver (U := U) J).obj ((sheafFiberFunctor J).obj T) ≅ T := by
  have : IsIso ((presheafToSheaf J (Type v)).map (fiberCoproductToBase
      (toSheafify J (yoneda.obj U)) ((sheafToPresheaf J (Type v)).map T.hom))) :=
    isIso_map_fiberCoproductToBase J _ _
  exact Over.isoMk ((@asIso _ _ _ _ _ this) ≪≫
      asIso ((sheafificationAdjunction J (Type v)).counit.app T.left))
    (presheafToSheaf_map_comp_counit J _ _ _ (fiberCoproductToBase_comp _ _))

/-- The functor `Sh(C/U) ⥤ Sh(C)/h_U^#` is essentially surjective. -/
instance essSurj_sheafFunctorToOver : (sheafFunctorToOver (U := U) J).EssSurj where
  mem_essImage T := ⟨(sheafFiberFunctor J).obj T, ⟨sheafFunctorToOverObjIso J T⟩⟩

omit [J.WEqualsLocallyBijective (Type v)] in
/-- The morphism to `U` of a section of the coproduct presheaf, in the associated sheaves. -/
lemma sheafifyMap_presheafToYoneda_app (G : (Over U)ᵒᵖ ⥤ Type v) (V : Cᵒᵖ)
    (p : (presheaf G).obj V) :
    (sheafifyMap J (presheafToYoneda G)).app V ((toSheafify J (presheaf G)).app V p) =
      (toSheafify J (yoneda.obj U)).app V p.1 :=
  (ConcreteCategory.congr_hom (congrArg (fun φ : presheaf G ⟶ sheafify J (yoneda.obj U) ↦ φ.app V)
    (toSheafify_naturality J (presheafToYoneda G))) p).symm

omit [J.WEqualsLocallyBijective (Type v)] in
/-- The restriction of a section of `G`, in the sheaf associated to the coproduct presheaf. -/
lemma toSheafify_app_map_homMk (G : (Over U)ᵒᵖ ⥤ Type v) {V V' : C} {φ : V ⟶ U}
    (s : G.obj (op (Over.mk φ))) (h : V' ⟶ V) {ψ : V' ⟶ U} (hψ : h ≫ φ = ψ) :
    (toSheafify J (presheaf G)).app (op V')
        (⟨ψ, G.map (Over.homMk h hψ : Over.mk ψ ⟶ Over.mk φ).op s⟩ :
          Σ χ : V' ⟶ U, G.obj (op (Over.mk χ))) =
      (sheafify J (presheaf G)).map h.op ((toSheafify J (presheaf G)).app (op V)
        (⟨φ, s⟩ : Σ χ : V ⟶ U, G.obj (op (Over.mk χ)))) :=
  (congrArg ((toSheafify J (presheaf G)).app (op V'))
    (sigmaMk_eq G s (Over.homMk h hψ) (Over.homMk h rfl : Over.mk (h ≫ φ) ⟶ Over.mk φ) rfl)).trans
    (NatTrans.naturality_apply (toSheafify J (presheaf G)) h.op
      (⟨φ, s⟩ : Σ χ : V ⟶ U, G.obj (op (Over.mk χ))))

/-- The morphism from a presheaf `G` on `C/U` to the fibre of the sheaf associated to its coproduct
presheaf. -/
def sheafUnitApp (G : (Over U)ᵒᵖ ⥤ Type v) :
    G ⟶ fiber (toSheafify J (yoneda.obj U)) (sheafifyMap J (presheafToYoneda G)) where
  app W := ↾fun s ↦ ⟨(toSheafify J (presheaf G)).app (op W.unop.left) ⟨W.unop.hom, s⟩,
    sheafifyMap_presheafToYoneda_app J G _ _⟩
  naturality W W' g := by
    ext s
    refine Subtype.ext ?_
    have key : ((presheaf G).map ((Over.forget U).op.map g))
        (⟨W.unop.hom, s⟩ : Σ φ : W.unop.left ⟶ U, G.obj (op (Over.mk φ))) =
          ⟨W'.unop.hom, G.map g s⟩ :=
      sigmaMk_eq G s _ g.unop rfl
    exact (congrArg (fun t ↦ (toSheafify J (presheaf G)).app (op W'.unop.left) t) key).symm.trans
      (NatTrans.naturality_apply (toSheafify J (presheaf G)) ((Over.forget U).op.map g)
        (⟨W.unop.hom, s⟩ : Σ φ : W.unop.left ⟶ U, G.obj (op (Over.mk φ))))

/-- The morphism from `G` to the fibre of the sheaf associated to its coproduct presheaf is locally
surjective. -/
instance isLocallySurjective_sheafUnitApp (G : (Over U)ᵒᵖ ⥤ Type v) :
    Presheaf.IsLocallySurjective (J.over U) (sheafUnitApp J G) where
  imageSieve_mem {W} t := by
    rw [GrothendieckTopology.mem_over_iff]
    refine J.transitive (Presheaf.imageSieve_mem J (toSheafify J (presheaf G)) t.1) _ ?_
    rintro V g ⟨⟨ψ, s⟩, hp⟩
    have hψ : (toSheafify J (yoneda.obj U)).app (op V) ψ =
        (toSheafify J (yoneda.obj U)).app (op V) (g ≫ W.hom) :=
      (sheafifyMap_presheafToYoneda_app J G (op V) ⟨ψ, s⟩).symm.trans <|
        (congrArg ((sheafifyMap J (presheafToYoneda G)).app (op V)) hp).trans <|
        (NatTrans.naturality_apply (sheafifyMap J (presheafToYoneda G)) g.op t.1).trans <|
        (congrArg ((sheafify J (yoneda.obj U)).map g.op) t.2).trans
          (NatTrans.naturality_apply (toSheafify J (yoneda.obj U)) g.op W.hom).symm
    have hmem : Presheaf.equalizerSieve (F := yoneda.obj U) (X := op V) ψ (g ≫ W.hom) ∈ J V :=
      Presheaf.equalizerSieve_mem J _ _ _ hψ
    refine J.superset_covering (fun V' h hh ↦ ?_) hmem
    rw [Sieve.pullback_apply, Sieve.overEquiv_iff]
    have hw : h ≫ ψ = (h ≫ g) ≫ W.hom := by rw [Category.assoc]; exact hh
    refine ⟨G.map (Over.homMk h hw : Over.mk ((h ≫ g) ≫ W.hom) ⟶ Over.mk ψ).op s,
      Subtype.ext ((toSheafify_app_map_homMk J G s h hw).trans ?_)⟩
    exact (congrArg ((sheafify J (presheaf G)).map h.op) hp).trans
      ((sheafify J (presheaf G)).map_comp_apply g.op h.op t.1).symm

/-- The morphism from `G` to the fibre of the sheaf associated to its coproduct presheaf is locally
injective. -/
instance isLocallyInjective_sheafUnitApp (G : (Over U)ᵒᵖ ⥤ Type v) :
    Presheaf.IsLocallyInjective (J.over U) (sheafUnitApp J G) where
  equalizerSieve_mem {W} x y h := by
    rw [GrothendieckTopology.mem_over_iff]
    have h' : (toSheafify J (presheaf G)).app (op W.unop.left)
          (⟨W.unop.hom, x⟩ : Σ φ : W.unop.left ⟶ U, G.obj (op (Over.mk φ)))
        = (toSheafify J (presheaf G)).app (op W.unop.left)
          (⟨W.unop.hom, y⟩ : Σ φ : W.unop.left ⟶ U, G.obj (op (Over.mk φ))) :=
      congrArg Subtype.val h
    have hmem : Presheaf.equalizerSieve (F := presheaf G) (X := op W.unop.left)
        ⟨W.unop.hom, x⟩ ⟨W.unop.hom, y⟩ ∈ J W.unop.left :=
      Presheaf.equalizerSieve_mem J _ _ _ h'
    refine J.superset_covering ?_ hmem
    intro V g hg
    rw [Sieve.overEquiv_iff]
    have hg' : (⟨g ≫ W.unop.hom, G.map (Over.homMk g rfl :
          Over.mk (g ≫ W.unop.hom) ⟶ W.unop).op x⟩ : Σ φ : V ⟶ U, G.obj (op (Over.mk φ)))
        = ⟨g ≫ W.unop.hom, G.map (Over.homMk g rfl :
            Over.mk (g ≫ W.unop.hom) ⟶ W.unop).op y⟩ := hg
    simpa using hg'

/-- The natural transformation from a sheaf on `C/U` to the fibre of its image over `h_U^#`. -/
def sheafUnit :
    𝟭 (Sheaf (J.over U) (Type v)) ⟶ sheafFunctorToOver (U := U) J ⋙ sheafFiberFunctor J where
  app G := ObjectProperty.homMk (sheafUnitApp J G.obj)
  naturality G G' η := by
    refine Sheaf.hom_ext ?_
    ext W s
    refine Subtype.ext ?_
    exact (((presheafFunctor (U := U)).map η.hom).comp_app_apply (toSheafify J (presheaf G'.obj))
        (op W.unop.left)
        (⟨W.unop.hom, s⟩ : Σ φ : W.unop.left ⟶ U, G.obj.obj (op (Over.mk φ)))).symm.trans
      ((congrArg (fun α : presheaf G.obj ⟶ sheafify J (presheaf G'.obj) ↦ α.app (op W.unop.left)
          (⟨W.unop.hom, s⟩ : Σ φ : W.unop.left ⟶ U, G.obj.obj (op (Over.mk φ))))
        (toSheafify_naturality J ((presheafFunctor (U := U)).map η.hom))).trans
        ((toSheafify J (presheaf G.obj)).comp_app_apply
          (sheafifyMap J ((presheafFunctor (U := U)).map η.hom)) (op W.unop.left)
          (⟨W.unop.hom, s⟩ : Σ φ : W.unop.left ⟶ U, G.obj.obj (op (Over.mk φ)))))

/-- A sheaf on `C/U` is isomorphic to the fibre of its image over `h_U^#`. -/
instance isIso_sheafUnit_app (G : Sheaf (J.over U) (Type v)) :
    IsIso ((sheafUnit J (U := U)).app G) := by
  rw [← Sheaf.isLocallyBijective_iff_isIso (A := Type v)]
  exact ⟨inferInstanceAs (Presheaf.IsLocallyInjective (J.over U) (sheafUnitApp J G.obj)),
    inferInstanceAs (Presheaf.IsLocallySurjective (J.over U) (sheafUnitApp J G.obj))⟩

/-- The natural transformation `sheafUnit` is an isomorphism. -/
instance isIso_sheafUnit : IsIso (sheafUnit J (U := U)) := NatIso.isIso_of_isIso_app _

/-- A sheaf on `C/U` is the fibre of its image over `h_U^#`, naturally. -/
def sheafUnitIso :
    𝟭 (Sheaf (J.over U) (Type v)) ≅ sheafFunctorToOver (U := U) J ⋙ sheafFiberFunctor J :=
  asIso (sheafUnit J)

/-- The functor `Sh(C)/h_U^# ⥤ Sh(C/U)` is faithful. -/
instance faithful_sheafFiberFunctor : (sheafFiberFunctor (U := U) J).Faithful where
  map_injective := by
    intro T T' f g h
    refine Over.OverMorphism.ext (Sheaf.hom_ext ?_)
    ext X s
    have hsep : Presieve.IsSeparated J T'.left.obj :=
      ((isSheaf_iff_isSheaf_of_type J T'.left.obj).1 T'.left.property).isSeparated
    refine (hsep _ (Presheaf.imageSieve_mem J (toSheafify J (yoneda.obj U))
      (T.hom.hom.app X s))).ext (fun {Y} {k} hk ↦ ?_)
    obtain ⟨a, ha⟩ := hk
    have hmem : T.hom.hom.app (op Y) (T.left.obj.map k.op s)
        = (toSheafify J (yoneda.obj U)).app (op Y) a := by
      rw [NatTrans.naturality_apply T.hom.hom k.op s, ← ha]
    have h' := congrArg (fun m : (sheafFiberFunctor J).obj T ⟶ (sheafFiberFunctor J).obj T' ↦
        ((m.hom.app (op (Over.mk a))) (⟨T.left.obj.map k.op s, hmem⟩ :
          ToType (((sheafFiberFunctor J).obj T).obj.obj (op (Over.mk a))))).1) h
    have h'' : f.left.hom.app (op Y) (T.left.obj.map k.op s)
        = g.left.hom.app (op Y) (T.left.obj.map k.op s) := h'
    exact ((NatTrans.naturality_apply f.left.hom k.op s).symm.trans h'').trans
      (NatTrans.naturality_apply g.left.hom k.op s)

/-- The functor `Sh(C/U) ⥤ Sh(C)/h_U^#` is faithful. -/
instance faithful_sheafFunctorToOver : (sheafFunctorToOver (U := U) J).Faithful :=
  Functor.Faithful.of_comp_iso (sheafUnitIso J).symm

/-- The functor `Sh(C/U) ⥤ Sh(C)/h_U^#` is full. -/
instance full_sheafFunctorToOver : (sheafFunctorToOver (U := U) J).Full :=
  Functor.Full.of_comp_faithful_iso (sheafUnitIso J).symm

/-- The functor `Sh(C/U) ⥤ Sh(C)/h_U^#` is an equivalence. -/
@[stacks 00Y1]
instance isEquivalence_sheafFunctorToOver : (sheafFunctorToOver (U := U) J).IsEquivalence where

variable [HasWeakSheafify (J.over U) (Type v)]

section

variable [((Over.forget U).sheafPushforwardContinuous (Type v) (J.over U) J).IsRightAdjoint]

/-- The functor `Sh(C/U) ⥤ Sh(C)/h_U^#` followed by the forgetful functor is the extension `j_!` of
sheaves. -/
def sheafFunctorToOverForgetIso :
    sheafFunctorToOver (U := U) J ⋙ Over.forget _ ≅
      (Over.forget U).sheafPullback (Type v) (J.over U) J :=
  Functor.isoWhiskerLeft (sheafToPresheaf (J.over U) (Type v)) (sheafifyNatIso (U := U) J).symm ≪≫
    Functor.isoWhiskerRight (asIso (sheafificationAdjunction (J.over U) (Type v)).counit)
      ((Over.forget U).sheafPullback (Type v) (J.over U) J)

end

end

end CategoryTheory.OverShriek
