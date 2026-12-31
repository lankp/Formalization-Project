/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ElementSiteExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionExact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extension by zero from the site of elements of a presheaf

Let `(C, J)` be a site, `R` a sheaf of rings on it and `K` a presheaf of sets on `C`. The *site of
elements* of `K` has as objects the pairs `(X, t)` with `t ∈ K(X)`; it is `(K.Elements)ᵒᵖ` with a
topology for which the projection to `C` is continuous. Restriction of sheaves of modules along the
projection has a left adjoint, the extension by zero `j_{K!}`, and `j_{K!} G` is the sheafification
of the presheaf with sections `⨁_{t ∈ K(X)} G(X, t)`.

## Main definitions

* `DCAG.Sites.ExtensionByZero.OverElements.directSumPresheaf`: the presheaf with these direct sums
  as sections.

## Main results

* `DCAG.Sites.ExtensionByZero.OverElements.directSumPresheafIso`,
  `DCAG.Sites.ExtensionByZero.OverElements.extensionByZeroPresheafSectionIso`: the direct sum
  formula for the presheaf-level pullback.
* `DCAG.Sites.ExtensionByZero.OverElements.extensionByZero_preservesMonomorphisms`: extension by
  zero preserves monomorphisms.
* `DCAG.Sites.ExtensionByZero.OverElements.preservesInjectiveObjects_pushforward_proj`: restriction
  preserves injective objects.

## References

* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
* [Stacks Project, Tag 03DI](https://stacks.math.columbia.edu/tag/03DI)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero.OverElements

universe u c

variable {C : Type c} [Category.{u} C] (K : Cᵒᵖ ⥤ Type u)

/-- The projection `(X, t) ↦ X` from the site of elements of `K` to `C`. -/
abbrev proj : (K.Elements)ᵒᵖ ⥤ C := (Functor.Elements.π K).leftOp

/-- The object `(X, t)` of the site of elements of `K`. -/
abbrev elt (X : Cᵒᵖ) (t : K.obj X) : (K.Elements)ᵒᵖ := op (K.elementsMk X t)

/-- The morphism from `(Y, K(f)(t))` to `(X, t)` over `f`. -/
def eltHom {X Y : Cᵒᵖ} (f : X ⟶ Y) (t : K.obj X) : elt K Y (K.map f t) ⟶ elt K X t :=
  Quiver.Hom.op (Functor.Elements.homMk (x := K.elementsMk X t) (y := K.elementsMk Y (K.map f t))
    f rfl)

variable (S : Cᵒᵖ ⥤ RingCat.{u})

/-- The modules `G(X, t)`, for `t ∈ K(X)`. -/
abbrev presheafSummands (G : PresheafOfModules.{u} ((proj K).op ⋙ S)) (X : Cᵒᵖ) :
    K.obj X → ModuleCat (S.obj X) :=
  fun t => G.obj (op (elt K X t))

/-- The restriction map of `G` from `G(X, t)` to `G(Y, K(f)(t))`. -/
noncomputable def summandRestriction (G : PresheafOfModules.{u} ((proj K).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (t : K.obj X) :
    presheafSummands K S G X t ⟶
      (ModuleCat.restrictScalars (S.map f).hom).obj
        (presheafSummands K S G Y (K.map f t)) :=
  G.map (eltHom K f t).op

/-- The restriction map of `directSumPresheaf` along `f`: it sends the summand of `t` to that of
`K(f)(t)` by the restriction map of `G`. -/
noncomputable def presheafRestriction (G : PresheafOfModules.{u} ((proj K).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (∐ presheafSummands K S G X) ⟶
      (ModuleCat.restrictScalars (S.map f).hom).obj (∐ presheafSummands K S G Y) :=
  Sigma.desc fun t =>
    summandRestriction K S G f t ≫
      (ModuleCat.restrictScalars (S.map f).hom).map
        (Sigma.ι (presheafSummands K S G Y) (K.map f t))

/-- The map `presheafRestriction` on the summand of `t`. -/
@[reassoc]
lemma ι_comp_presheafRestriction (G : PresheafOfModules.{u} ((proj K).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (t : K.obj X) :
    Sigma.ι (presheafSummands K S G X) t ≫ presheafRestriction K S G f =
      summandRestriction K S G f t ≫
        (ModuleCat.restrictScalars (S.map f).hom).map
          (Sigma.ι (presheafSummands K S G Y) (K.map f t)) :=
  Sigma.ι_comp_desc _ _

/-- The map `presheafRestriction` on an element of the summand of `t`. -/
@[simp]
lemma presheafRestriction_ι_apply (G : PresheafOfModules.{u} ((proj K).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (t : K.obj X) (s : K.obj Y)
    (h : K.map f t = s) (x : G.obj (op (elt K X t))) :
    presheafRestriction K S G f (Sigma.ι (presheafSummands K S G X) t x) =
      Sigma.ι (presheafSummands K S G Y) s
        (G.restrictₛₗ (Quiver.Hom.op (Functor.Elements.homMk (x := K.elementsMk X t)
          (y := K.elementsMk Y s) f h)).op x) := by
  subst h
  exact congrArg (fun k => k x) (ι_comp_presheafRestriction K S G f t)

/-- The presheaf of modules with sections `⨁_{t ∈ K(X)} G(X, t)`. -/
noncomputable def directSumPresheaf (G : PresheafOfModules.{u} ((proj K).op ⋙ S)) :
    PresheafOfModules.{u} S where
  obj X := ∐ presheafSummands K S G X
  map f := presheafRestriction K S G f
  map_id X := by
    apply Sigma.hom_ext; intro t; ext x
    change presheafRestriction K S G (𝟙 X) (Sigma.ι (presheafSummands K S G X) t x) =
      Sigma.ι (presheafSummands K S G X) t x
    rw [presheafRestriction_ι_apply K S G (𝟙 X) t t (by simp)]
    change Sigma.ι (presheafSummands K S G X) t (G.map (𝟙 _) x) = _
    simp
  map_comp {X Y Z} f g := by
    apply Sigma.hom_ext; intro t; ext x
    change presheafRestriction K S G (f ≫ g)
        (Sigma.ι (presheafSummands K S G X) t x) =
      presheafRestriction K S G g
        (presheafRestriction K S G f (Sigma.ι (presheafSummands K S G X) t x))
    rw [presheafRestriction_ι_apply K S G (f ≫ g) t (K.map g (K.map f t)) (by simp),
      presheafRestriction_ι_apply K S G f t (K.map f t) rfl,
      presheafRestriction_ι_apply K S G g (K.map f t) (K.map g (K.map f t)) rfl]
    change @Eq (↑(∐ presheafSummands K S G Z)) _ _
    exact congrArg
      (fun y : G.obj (op (elt K Z (K.map g (K.map f t)))) =>
        Sigma.ι (presheafSummands K S G Z) (K.map g (K.map f t)) y)
      (G.map_comp_apply (eltHom K f t).op (eltHom K g (K.map f t)).op x)

/-- Restriction of presheaves of modules along the projection of the site of elements. -/
noncomputable abbrev restrictionFunctor :
    PresheafOfModules.{u} S ⥤ PresheafOfModules.{u} ((proj K).op ⋙ S) :=
  PresheafOfModules.pushforward (F := proj K) (𝟙 ((proj K).op ⋙ S))

/-- The component `G(X, t) ⟶ H(X)` of a morphism from `G` to the restriction of `H`. -/
noncomputable def descComponent {G : PresheafOfModules.{u} ((proj K).op ⋙ S)}
    {H : PresheafOfModules.{u} S} (α : G ⟶ (restrictionFunctor K S).obj H) (X : Cᵒᵖ)
    (t : K.obj X) : presheafSummands K S G X t ⟶ H.obj X :=
  α.app (op (elt K X t))

/-- The morphism from `G` to the restriction of `directSumPresheaf G`, the inclusion of the summand
of `t` at `(X, t)`. -/
noncomputable def directSumInclusion (G : PresheafOfModules.{u} ((proj K).op ⋙ S)) :
    G ⟶ (restrictionFunctor K S).obj (directSumPresheaf K S G) where
  app := fun x => Sigma.ι (presheafSummands K S G x.unop.unop.obj) x.unop.unop.val
  naturality := by
    rintro ⟨@⟨X, t⟩⟩ ⟨@⟨Y, s⟩⟩ ⟨g, hg⟩
    ext x
    change Sigma.ι (presheafSummands K S G Y) s (G.restrictₛₗ _ x) =
      presheafRestriction K S G g (Sigma.ι (presheafSummands K S G X) t x)
    exact (presheafRestriction_ι_apply K S G g t s hg x).symm

/-- The maps `⨁_t G(X, t) ⟶ H(X)` induced by `α` commute with the restriction maps. -/
lemma presheafRestriction_comp_desc
    {G : PresheafOfModules.{u} ((proj K).op ⋙ S)} {H : PresheafOfModules.{u} S}
    (α : G ⟶ (restrictionFunctor K S).obj H) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    presheafRestriction K S G f ≫
        (ModuleCat.restrictScalars (S.map f).hom).map (Sigma.desc (descComponent K S α Y)) =
      Sigma.desc (descComponent K S α X) ≫ H.map f := by
  apply Sigma.hom_ext; intro t
  rw [ι_comp_presheafRestriction_assoc, ← Functor.map_comp, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc_assoc]
  exact α.naturality _

/-- The morphism `directSumPresheaf G ⟶ H` that corresponds to a morphism from `G` to the
restriction of `H`. -/
noncomputable def directSumDesc
    {G : PresheafOfModules.{u} ((proj K).op ⋙ S)} {H : PresheafOfModules.{u} S}
    (α : G ⟶ (restrictionFunctor K S).obj H) : directSumPresheaf K S G ⟶ H where
  app X := Sigma.desc (descComponent K S α X)
  naturality {_ _} f := presheafRestriction_comp_desc K S α f

variable [EssentiallySmall.{u} (K.Elements)ᵒᵖ]

/-- Restriction of presheaves of modules to the site of elements has a left adjoint. -/
instance presheafRestrictionIsRightAdjoint :
    (PresheafOfModules.pushforward.{u} (F := proj K)
      (𝟙 ((proj K).op ⋙ S))).IsRightAdjoint :=
  PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall.{u} _

/-- The adjunction between extension by zero and restriction of presheaves of modules. -/
noncomputable abbrev restrictionAdjunction :=
  PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := proj K)
    (R := S) (S := (proj K).op ⋙ S) (𝟙 ((proj K).op ⋙ S))

/-- The morphism from the direct sum presheaf to the pullback of `G`, induced by the unit of the
adjunction. -/
noncomputable def directSumComparison (G : PresheafOfModules.{u} ((proj K).op ⋙ S)) :
    directSumPresheaf K S G ⟶ (PresheafOfModules.pullback
      (F := proj K) (𝟙 ((proj K).op ⋙ S))).obj G :=
  directSumDesc K S ((restrictionAdjunction K S).unit.app G)

/-- The morphism from the pullback of `G` to the direct sum presheaf, induced by
`directSumInclusion`. -/
noncomputable def directSumComparisonInv (G : PresheafOfModules.{u} ((proj K).op ⋙ S)) :
    (PresheafOfModules.pullback
      (F := proj K) (𝟙 ((proj K).op ⋙ S))).obj G ⟶ directSumPresheaf K S G :=
  ((restrictionAdjunction K S).homEquiv G (directSumPresheaf K S G)).symm
    (directSumInclusion K S G)

/-- The direct sum presheaf is the pullback of `G` along the projection. -/
noncomputable def directSumPresheafIso (G : PresheafOfModules.{u} ((proj K).op ⋙ S)) :
    directSumPresheaf K S G ≅ (PresheafOfModules.pullback
      (F := proj K) (𝟙 ((proj K).op ⋙ S))).obj G where
  hom := directSumComparison K S G
  inv := directSumComparisonInv K S G
  hom_inv_id := by
    apply PresheafOfModules.hom_ext; intro X; apply Sigma.hom_ext; intro t
    change Sigma.ι (presheafSummands K S G X) t ≫
      Sigma.desc (descComponent K S ((restrictionAdjunction K S).unit.app G) X) ≫
        (directSumComparisonInv K S G).app X =
      Sigma.ι (presheafSummands K S G X) t ≫ 𝟙 _
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    exact congrArg (fun β => β.app (op (elt K X t)))
      (((restrictionAdjunction K S).homEquiv_unit G _
          (directSumComparisonInv K S G)).symm.trans
        (Equiv.apply_symm_apply _ _))
  inv_hom_id := by
    apply ((restrictionAdjunction K S).homEquiv G _).injective
    rw [(restrictionAdjunction K S).homEquiv_naturality_right]
    change ((restrictionAdjunction K S).homEquiv G (directSumPresheaf K S G))
      (((restrictionAdjunction K S).homEquiv G (directSumPresheaf K S G)).symm
        (directSumInclusion K S G)) ≫
        (restrictionFunctor K S).map (directSumComparison K S G) = _
    rw [Equiv.apply_symm_apply, (restrictionAdjunction K S).homEquiv_id]
    apply PresheafOfModules.hom_ext
    rintro ⟨@⟨X, t⟩⟩
    change Sigma.ι (presheafSummands K S G X) t ≫
      Sigma.desc (descComponent K S ((restrictionAdjunction K S).unit.app G) X) =
      ((restrictionAdjunction K S).unit.app G).app (op (elt K X t))
    exact Sigma.ι_comp_desc (descComponent K S ((restrictionAdjunction K S).unit.app G) X) t

section Sheaves

variable (J : GrothendieckTopology C) (JD : GrothendieckTopology (K.Elements)ᵒᵖ)
  (R : Sheaf J RingCat.{u}) [(proj K).IsContinuous JD J]

/-- The restriction of `R` to the site of elements. -/
abbrev restrictedRingSheaf : Sheaf JD RingCat.{u} :=
  ((proj K).sheafPushforwardContinuous RingCat.{u} JD J).obj R

/-- Restriction of presheaves of modules over the underlying presheaf of `R` has a left adjoint. -/
instance presheafRestrictionSheafIsRightAdjoint :
    (PresheafOfModules.pushforward.{u} (F := proj K) (R := R.obj)
      (S := (restrictedRingSheaf K J JD R).obj)
      (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶
          (restrictedRingSheaf K J JD R)).hom).IsRightAdjoint :=
  presheafRestrictionIsRightAdjoint K R.obj

/-- The modules `G(V, t)`, for `t ∈ K(V)` and a sheaf of modules `G`. -/
abbrev extensionByZeroSummands (G : SheafOfModules.{u} (restrictedRingSheaf K J JD R))
    (V : C) : K.obj (op V) → ModuleCat (R.obj.obj (op V)) :=
  fun t => G.val.obj (op (elt K (op V) t))

/-- The sections over `V` of the presheaf-level pullback of `G` are `⨁_{t ∈ K(V)} G(V, t)`. -/
@[stacks 03DI "for the site of elements of a presheaf of sets"]
noncomputable def extensionByZeroPresheafSectionIso
    (G : SheafOfModules.{u} (restrictedRingSheaf K J JD R)) (V : C) :
    ((PresheafOfModules.pullback.{u} (F := proj K) (R := R.obj)
      (S := (restrictedRingSheaf K J JD R).obj)
      (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom).obj
          G.val).obj (op V) ≅
      (∐ extensionByZeroSummands K J JD R G V) := by
  let comparison : (∐ extensionByZeroSummands K J JD R G V) ⟶
      ((PresheafOfModules.pullback.{u} (F := proj K) (R := R.obj)
        (S := (restrictedRingSheaf K J JD R).obj)
        (𝟙 (restrictedRingSheaf K J JD R) :
          (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom).obj
            G.val).obj (op V) :=
    Sigma.desc fun t =>
      (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
        (F := proj K) (R := R.obj) (S := (restrictedRingSheaf K J JD R).obj)
        (𝟙 (restrictedRingSheaf K J JD R) :
          (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom).unit.app
            G.val).app (op (elt K (op V) t)))
  have : IsIso comparison := by
    change IsIso (((PresheafOfModules.evaluation R.obj (op V)).mapIso
      (directSumPresheafIso K R.obj G.val)).hom)
    infer_instance
  exact (asIso comparison).symm

/-- On the summand of `t`, the inverse of `extensionByZeroPresheafSectionIso` is the unit of the
adjunction at `(V, t)`. The equality is heterogeneous, since the two rings of sections are equal by
definition only. -/
theorem extensionByZeroPresheafSectionIso_inv_ι
    (G : SheafOfModules.{u} (restrictedRingSheaf K J JD R)) (V : C) (t : K.obj (op V)) :
    HEq (Limits.Sigma.ι (extensionByZeroSummands K J JD R G V) t ≫
      (extensionByZeroPresheafSectionIso K J JD R G V).inv)
    (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      (F := proj K) (R := R.obj) (S := (restrictedRingSheaf K J JD R).obj)
      (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom).unit.app
          G.val).app (op (elt K (op V) t))) := by
  apply heq_of_eq
  change Sigma.ι (extensionByZeroSummands K J JD R G V) t ≫
    (directSumComparison K R.obj G.val).app (op V) = _
  exact Sigma.ι_comp_desc (f := extensionByZeroSummands K J JD R G V)
    (P := ((PresheafOfModules.pullback (F := proj K)
      (𝟙 ((proj K).op ⋙ R.obj))).obj G.val).obj (op V))
    (fun s => ((restrictionAdjunction K R.obj).unit.app G.val).app
      (op (elt K (op V) s))) t

variable [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of sheaves of modules to the site of elements has a left adjoint, the extension by
zero. -/
instance sheafRestrictionIsRightAdjoint :
    (SheafOfModules.pushforward.{u} (F := proj K)
      (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R))).IsRightAdjoint :=
  have := presheafRestrictionIsRightAdjoint K R.obj
  (SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := proj K) (𝟙 (restrictedRingSheaf K J JD R) :
      (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R))).isRightAdjoint

/-- The direct sum over `t ∈ K(V)` of the components of `f` at `(V, t)`. -/
noncomputable def extensionByZeroSummandsMap
    {G H : SheafOfModules.{u} (restrictedRingSheaf K J JD R)} (f : G ⟶ H) (V : C) :
    (∐ extensionByZeroSummands K J JD R G V) ⟶ (∐ extensionByZeroSummands K J JD R H V) :=
  Limits.Sigma.map
    (g := extensionByZeroSummands K J JD R G V)
    (f := extensionByZeroSummands K J JD R H V)
    (fun t => (f.val.app (op (elt K (op V) t)) :
      extensionByZeroSummands K J JD R G V t ⟶ extensionByZeroSummands K J JD R H V t))

omit [EssentiallySmall.{u} (K.Elements)ᵒᵖ] [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- If `f` is a monomorphism, then so is `extensionByZeroSummandsMap f`. -/
lemma extensionByZeroSummandsMap_mono
    {G H : SheafOfModules.{u} (restrictedRingSheaf K J JD R)} (f : G ⟶ H) (V : C) [Mono f] :
    Mono (extensionByZeroSummandsMap K J JD R f V) := by
  have hval : Mono f.val := by
    change Mono ((SheafOfModules.forget (restrictedRingSheaf K J JD R)).map f)
    infer_instance
  refine DCAG.Sites.OverModules.mono_sigmaMap _ fun t => ?_
  exact (ModuleCat.mono_iff_injective _).2
    (PresheafOfModules.injective_of_mono f.val (op (elt K (op V) t)))

omit [EssentiallySmall.{u} (K.Elements)ᵒᵖ] [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The map `extensionByZeroSummandsMap f` on a summand. -/
lemma ι_extensionByZeroSummandsMap
    {G H : SheafOfModules.{u} (restrictedRingSheaf K J JD R)} (f : G ⟶ H) (V : C)
    (t : K.obj (op V)) :
    Sigma.ι (extensionByZeroSummands K J JD R G V) t ≫ extensionByZeroSummandsMap K J JD R f V =
      (f.val.app (op (elt K (op V) t)) :
        extensionByZeroSummands K J JD R G V t ⟶ extensionByZeroSummands K J JD R H V t) ≫
      Sigma.ι (extensionByZeroSummands K J JD R H V) t :=
  Limits.Sigma.ι_map (g := extensionByZeroSummands K J JD R G V)
    (f := extensionByZeroSummands K J JD R H V) _ t

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The isomorphism `extensionByZeroPresheafSectionIso` is natural in the sheaf of modules. -/
lemma extensionByZeroSectionMap_naturality
    {G H : SheafOfModules.{u} (restrictedRingSheaf K J JD R)} (f : G ⟶ H) (V : C) :
    ((PresheafOfModules.pullback.{u} (F := proj K)
        (R := R.obj) (S := (restrictedRingSheaf K J JD R).obj)
        (𝟙 (restrictedRingSheaf K J JD R) :
          (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom).map
          f.val).app (op V) ≫
      (extensionByZeroPresheafSectionIso K J JD R H V).hom =
      (extensionByZeroPresheafSectionIso K J JD R G V).hom ≫
      extensionByZeroSummandsMap K J JD R f V := by
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{u}
    (F := proj K) (R := R.obj) (S := (restrictedRingSheaf K J JD R).obj)
    (𝟙 (restrictedRingSheaf K J JD R) :
      (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom
  refine (Iso.inv_comp_eq _).1 (Sigma.hom_ext _ _ fun t => ?_)
  have hG' := eq_of_heq (extensionByZeroPresheafSectionIso_inv_ι K J JD R G V t)
  have hH' := eq_of_heq (extensionByZeroPresheafSectionIso_inv_ι K J JD R H V t)
  have hnat' :
      ((adj.unit.app G.val).app (op (elt K (op V) t))) ≫
          ((PresheafOfModules.pullback _).map f.val).app (op V) =
        f.val.app (op (elt K (op V) t)) ≫ ((adj.unit.app H.val).app (op (elt K (op V) t))) :=
    (congrArg (fun g => g.app (op (elt K (op V) t))) (adj.unit.naturality f.val)).symm
  have hUnit : ((adj.unit.app H.val).app (op (elt K (op V) t))) ≫
        (extensionByZeroPresheafSectionIso K J JD R H V).hom =
      Sigma.ι (extensionByZeroSummands K J JD R H V) t :=
    ((Iso.comp_inv_eq _).1 hH').symm
  have hι := (ι_extensionByZeroSummandsMap K J JD R f V t).symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hG').trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hnat').trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hUnit).trans hι)))))

variable [EssentiallySmall.{u} C]

/-- Extension by zero from the site of elements preserves monomorphisms. -/
@[stacks 03DJ "for the site of elements of a presheaf of sets, monomorphisms"]
lemma extensionByZero_preservesMonomorphisms :
    Functor.PreservesMonomorphisms (SheafOfModules.pullback.{u}
      (F := proj K) (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R))) := by
  have := presheafRestrictionIsRightAdjoint K R.obj
  have : HasSheafify J AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{u} J AddCommGrpCat.{u}
  refine ⟨fun {G H} f hf => ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (SheafOfModules.pullbackIso (𝟙 (restrictedRingSheaf K J JD R)))
      (Arrow.mk f))).2 ?_⟩
  have hP : Mono ((PresheafOfModules.pullback.{u} (F := proj K)
      (R := R.obj) (S := (restrictedRingSheaf K J JD R).obj)
      (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom).map f.val) := by
    refine PresheafOfModules.mono_of_injective fun X => ?_
    rw [← ModuleCat.mono_iff_injective]
    refine ((Iso.eq_comp_inv _).2
      (extensionByZeroSectionMap_naturality K J JD R f X.unop)).symm ▸ ?_
    have : Mono f := hf
    have := extensionByZeroSummandsMap_mono K J JD R f X.unop
    infer_instance
  exact inferInstanceAs (Mono ((PresheafOfModules.sheafification (𝟙 R.obj)).map
    ((PresheafOfModules.pullback.{u} (F := proj K)
      (R := R.obj) (S := (restrictedRingSheaf K J JD R).obj)
      (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)).hom).map f.val)))

/-- Restriction of sheaves of modules to the site of elements preserves injective objects. -/
@[stacks 03F3 "part (1), for the site of elements of a presheaf of sets",
  sga "4 V 4.11" "1) injective case", sga "4 V 2.3.2" "more general"]
theorem preservesInjectiveObjects_pushforward_proj :
    (SheafOfModules.pushforward.{u} (F := proj K)
      (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶
          (restrictedRingSheaf K J JD R))).PreservesInjectiveObjects :=
  have := extensionByZero_preservesMonomorphisms K J JD R
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (SheafOfModules.pullbackPushforwardAdjunction
      (F := proj K) (𝟙 (restrictedRingSheaf K J JD R) :
        (restrictedRingSheaf K J JD R) ⟶ (restrictedRingSheaf K J JD R)))

end Sheaves

end DCAG.Sites.ExtensionByZero.OverElements

end
