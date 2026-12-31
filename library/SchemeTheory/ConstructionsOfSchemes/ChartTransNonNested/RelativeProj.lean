/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/RelativeProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.Model
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Open

/-!
# The twisting sheaves over nested affine opens of a relative `Proj`

Let `A` be a quasi-coherent graded algebra over a scheme `S`. For affine opens `W ⊆ U` of `S`, the
twisting sheaves `𝒪(n)` on `Proj A(U)` and `Proj A(W)` are isomorphic over `W` [Stacks, Tag 01NO].

## Main definitions

* `pushNested`: the morphism from the direct image of `𝒪(n)` on `Proj A(U)` to that of `𝒪(n)` on
  `Proj A(W)`, on the relative `Proj`, for affine opens `W ⊆ U`.
* `cmpNested`: for affine opens `W ⊆ U` of the base, the isomorphism over `W` between the direct
  images of the `n`-th twists on `Proj A(U)` and `Proj A(W)`.
* `IsComposite`: on sections over `V`, `e₀` followed by `e₁` is `e₂`.
* `AgreeOn`: the isomorphisms `e₀` and `e₁` are equal on sections over `V`.
* `tailIso`: the isomorphism `c_* g_* R ≅ d_* N` for `g ≫ c = d` and an isomorphism `R ≅ N`.

## Main results

* `isIso_app_pushNested`: the morphism `pushNested` is an isomorphism on sections over every open
  which lies over `W`.
* `tailIso_hom_val_app`: on sections over `V`, `tailIso` is `e` over `d⁻¹V`.
* `pushNestedTail_hom_val_app`: on sections over `V`, the isomorphism `pushNestedTail` is a
  restriction followed by `restrictTwistIso`.
* `image_preimage_chart`: if `V` lies over `W`, the image in `Proj A(U)` of the preimage of `V` in
  `Proj A(W)` is the preimage of `V` in `Proj A(U)`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransNonNested
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ChartTransRelativeProj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

/-! ### Isomorphisms of modules on small opens -/

/-- The restriction map between equal opens is an isomorphism. -/
theorem isIso_presheaf_map_of_eq {X : Scheme.{u}} (M : X.Modules) {P Q : X.Opens}
    (hPQ : P = Q) (i : P ⟶ Q) : IsIso (M.presheaf.map i.op) :=
  have : IsIso i :=
    { out := ⟨eqToHom hPQ.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩ }
  inferInstance

/-- For an open immersion `p : X ⟶ Y` and `g : Y ⟶ Z`, the direct image under `g` of `M ⟶ p_*
(M|_X)` is an isomorphism on sections over an open whose preimage in `Y` is contained in the image
of `X`. -/
theorem isIso_app_map_restrictUnit {X Y Z : Scheme.{u}} (p : X ⟶ Y) [IsOpenImmersion p]
    (g : Y ⟶ Z) (M : Y.Modules) (V : Z.Opens) (hV : p ''ᵁ (p ⁻¹ᵁ (g ⁻¹ᵁ V)) = g ⁻¹ᵁ V) :
    IsIso (((Scheme.Modules.pushforward g).map
      ((Scheme.Modules.restrictAdjunction p).unit.app M)).app V) := by
  rw [Scheme.Modules.pushforward_map_app, Scheme.Modules.restrictAdjunction_unit_app_app]
  exact isIso_presheaf_map_of_eq M hV _

/-- A morphism of modules which is an isomorphism on sections over an open is bijective on them. -/
theorem bijective_val_app_of_isIso {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (V : X.Opens) [IsIso (φ.app V)] : Function.Bijective (φ.val.app (op V)).hom :=
  ConcreteCategory.bijective_of_isIso (φ.app V)

/-- A morphism of presheaves of modules which is bijective on sections over every open contained in
`W₀` is an isomorphism over `W₀`. -/
def localModuleEquivOfBijective {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N : PresheafOfModules.{u} 𝒪} (φ : M ⟶ N) (W₀ : Opens X)
    (hb : ∀ V : Opens X, V ≤ W₀ → Function.Bijective (φ.app (op V)).hom) :
    TopCat.Sheaf.LocalModuleEquiv M N W₀ where
  app V hV := LinearEquiv.ofBijective _ (hb V hV)
  naturality hV hWV s := by
    rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply]
    exact PresheafOfModules.app_resLE φ hWV s

/-- On sections, `localModuleEquivOfBijective φ W₀ hb` is `φ`. -/
@[simp]
theorem localModuleEquivOfBijective_app {X : TopCat.{u}}
    {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {M N : PresheafOfModules.{u} 𝒪} (φ : M ⟶ N) (W₀ : Opens X)
    (hb : ∀ V : Opens X, V ≤ W₀ → Function.Bijective (φ.app (op V)).hom)
    (V : Opens X) (hV : V ≤ W₀) (s : M.obj (op V)) :
    (localModuleEquivOfBijective φ W₀ hb).app V hV s = φ.app (op V) s :=
  rfl

/-- The isomorphism `b⁻¹ ∘ a : M ⟶ N` over `W₀` for isomorphisms `a : M ⟶ Q` and `b : N ⟶ Q` over
`W₀`. -/
def modelPair {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N Q : PresheafOfModules.{u} 𝒪} {W₀ : Opens X}
    (a : TopCat.Sheaf.LocalModuleEquiv M Q W₀) (b : TopCat.Sheaf.LocalModuleEquiv N Q W₀) :
    TopCat.Sheaf.LocalModuleEquiv M N W₀ :=
  a.trans b.symm

/-- On sections, `modelPair a b` is `a` followed by the inverse of `b`. -/
theorem modelPair_app {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N Q : PresheafOfModules.{u} 𝒪} {W₀ : Opens X}
    (a : TopCat.Sheaf.LocalModuleEquiv M Q W₀) (b : TopCat.Sheaf.LocalModuleEquiv N Q W₀)
    (V : Opens X) (hV : V ≤ W₀) (s : M.obj (op V)) :
    (modelPair a b).app V hV s = ((b.app V hV).symm) (a.app V hV s) :=
  TopCat.Sheaf.LocalModuleEquiv.trans_app a b.symm V hV s

/-! ### Composites and equality over an open -/

/-- On sections over `V`, `e₀` followed by `e₁` is `e₂`. -/
def IsComposite {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N P : PresheafOfModules.{u} 𝒪} {W₀ W₁ : Opens X}
    (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₁) (e₁ : TopCat.Sheaf.LocalModuleEquiv N P W₀)
    (e₂ : TopCat.Sheaf.LocalModuleEquiv M P W₀) (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁) :
    Prop :=
  ∀ s : M.obj (op V), e₁.app V hV₀ (e₀.app V hV₁ s) = e₂.app V hV₀ s

/-- The isomorphisms `e₀` and `e₁` are equal on sections over `V`. -/
def AgreeOn {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N : PresheafOfModules.{u} 𝒪} {W₀ W₁ : Opens X}
    (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₀) (e₁ : TopCat.Sheaf.LocalModuleEquiv M N W₁)
    (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁) : Prop :=
  ∀ s : M.obj (op V), e₀.app V hV₀ s = e₁.app V hV₁ s

/-- The isomorphism `modelPair a b` followed by `b` is `a`. -/
theorem isComposite_modelPair {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N Q : PresheafOfModules.{u} 𝒪} {W₀ : Opens X}
    (a : TopCat.Sheaf.LocalModuleEquiv M Q W₀) (b : TopCat.Sheaf.LocalModuleEquiv N Q W₀)
    (V : Opens X) (hV : V ≤ W₀) : IsComposite (modelPair a b) b a V hV hV :=
  fun s ↦ (congrArg (b.app _ hV) (modelPair_app a b V hV s)).trans
    (LinearEquiv.apply_symm_apply (b.app V hV) (a.app V hV s))

/-- If `e₀` and `e₀'` are equal over `V` and `e₀'` followed by `e₁` is `e₂`, then `e₀` followed by
`e₁` is `e₂`. -/
theorem isComposite_of_agreeOn {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N P : PresheafOfModules.{u} 𝒪} {W₀ W₁ W₂ : Opens X}
    (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₁) (e₀' : TopCat.Sheaf.LocalModuleEquiv M N W₂)
    (e₁ : TopCat.Sheaf.LocalModuleEquiv N P W₀) (e₂ : TopCat.Sheaf.LocalModuleEquiv M P W₀)
    (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁) (hV₂ : V ≤ W₂)
    (h : AgreeOn e₀ e₀' V hV₁ hV₂) (hc : IsComposite e₀' e₁ e₂ V hV₀ hV₂) :
    IsComposite e₀ e₁ e₂ V hV₀ hV₁ :=
  fun s ↦ (congrArg (e₁.app _ hV₀) (h s)).trans (hc s)

/-- Let `e₀` and `e₁` be isomorphisms `M ⟶ N` with `b₀ ∘ e₀ = a₀` and `b₁ ∘ e₁ = a₁`. If `t ∘ a₁ =
a₀` and `t ∘ b₁ = b₀`, then `e₀` and `e₁` are equal over `V`. -/
theorem agreeOn_of_model {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N Q₀ Q₁ : PresheafOfModules.{u} 𝒪} {W₀ W₁ : Opens X}
    (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₀) (e₁ : TopCat.Sheaf.LocalModuleEquiv M N W₁)
    (a₀ : TopCat.Sheaf.LocalModuleEquiv M Q₀ W₀) (b₀ : TopCat.Sheaf.LocalModuleEquiv N Q₀ W₀)
    (a₁ : TopCat.Sheaf.LocalModuleEquiv M Q₁ W₁) (b₁ : TopCat.Sheaf.LocalModuleEquiv N Q₁ W₁)
    (t : TopCat.Sheaf.LocalModuleEquiv Q₁ Q₀ W₀)
    (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁)
    (h₀ : IsComposite e₀ b₀ a₀ V hV₀ hV₀) (h₁ : IsComposite e₁ b₁ a₁ V hV₁ hV₁)
    (hα : IsComposite a₁ t a₀ V hV₀ hV₁) (hβ : IsComposite b₁ t b₀ V hV₀ hV₁) :
    AgreeOn e₁ e₀ V hV₁ hV₀ :=
  fun s ↦ (b₀.app V hV₀).injective
    (((hβ (e₁.app V hV₁ s)).symm.trans (congrArg (t.app _ hV₀) (h₁ s))).trans
      ((hα s).trans (h₀ s).symm))

/-- Let `a`, `b` and `c` be isomorphisms from `M`, `N` and `P` to `Q`. If `b ∘ e₀ = a`, `c ∘ e₁ = b`
and `c ∘ e₂ = a`, then `e₁ ∘ e₀ = e₂` over `V`. -/
theorem isComposite_of_model {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N P Q : PresheafOfModules.{u} 𝒪} {W₀ W₁ W₂ : Opens X}
    (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₁) (e₁ : TopCat.Sheaf.LocalModuleEquiv N P W₀)
    (e₂ : TopCat.Sheaf.LocalModuleEquiv M P W₀)
    (a : TopCat.Sheaf.LocalModuleEquiv M Q W₂) (b : TopCat.Sheaf.LocalModuleEquiv N Q W₂)
    (c : TopCat.Sheaf.LocalModuleEquiv P Q W₂)
    (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁) (hV₂ : V ≤ W₂)
    (h₀ : IsComposite e₀ b a V hV₂ hV₁) (h₁ : IsComposite e₁ c b V hV₂ hV₀)
    (h₂ : IsComposite e₂ c a V hV₂ hV₀) :
    IsComposite e₀ e₁ e₂ V hV₀ hV₁ :=
  fun s ↦ (c.app V hV₂).injective ((h₁ (e₀.app V hV₁ s)).trans ((h₀ s).trans (h₂ s).symm))

/-- Two isomorphisms to a sheaf are equal over `V` if they are equal over every open contained in a
member of a covering of `V`. -/
theorem agreeOn_of_cover {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N : PresheafOfModules.{u} 𝒪}
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf)
    {W₀ W₁ : Opens X} (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₀)
    (e₁ : TopCat.Sheaf.LocalModuleEquiv M N W₁) {ρ : Type u} (R : ρ → Opens X)
    (h : ∀ (r : ρ) (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁), V ≤ R r →
      AgreeOn e₀ e₁ V hV₀ hV₁)
    (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁) (hcov : V ≤ ⨆ r, R r) :
    AgreeOn e₀ e₁ V hV₀ hV₁ := by
  intro s
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf hN (fun r ↦ V ⊓ R r)
    (fun _ ↦ inf_le_left) (TopCat.Sheaf.le_iSup_inf_of_le hcov) fun r ↦ ?_
  refine Eq.trans (e₀.naturality hV₀ inf_le_left s).symm ?_
  refine Eq.trans ?_ (e₁.naturality hV₁ inf_le_left s)
  exact h r (V ⊓ R r) (inf_le_left.trans hV₀) (inf_le_left.trans hV₁) inf_le_right _

/-- For isomorphisms with values in a sheaf, `e₁ ∘ e₀ = e₂` holds over `V` if it holds over every
open contained in a member of a covering of `V`. -/
theorem isComposite_of_cover {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N P : PresheafOfModules.{u} 𝒪}
    (hP : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) P.presheaf)
    {W₀ W₁ : Opens X} (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₁)
    (e₁ : TopCat.Sheaf.LocalModuleEquiv N P W₀) (e₂ : TopCat.Sheaf.LocalModuleEquiv M P W₀)
    {ρ : Type u} (R : ρ → Opens X)
    (h : ∀ (r : ρ) (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁), V ≤ R r →
      IsComposite e₀ e₁ e₂ V hV₀ hV₁)
    (V : Opens X) (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁) (hcov : V ≤ ⨆ r, R r) :
    IsComposite e₀ e₁ e₂ V hV₀ hV₁ := by
  intro s
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf hP (fun r ↦ V ⊓ R r)
    (fun _ ↦ inf_le_left) (TopCat.Sheaf.le_iSup_inf_of_le hcov) fun r ↦ ?_
  refine Eq.trans (e₁.naturality hV₀ inf_le_left (e₀.app V hV₁ s)).symm ?_
  refine Eq.trans (congrArg (e₁.app _ (inf_le_left.trans hV₀))
    (e₀.naturality hV₁ (inf_le_left : V ⊓ R r ≤ V) s).symm) ?_
  refine Eq.trans ?_ (e₂.naturality hV₀ inf_le_left s)
  exact h r (V ⊓ R r) (inf_le_left.trans hV₀) (inf_le_left.trans hV₁) inf_le_right _

/-! ### Direct images along a composite -/

/-- The isomorphism `c_* g_* R ≅ d_* N` for `g ≫ c = d` and an isomorphism `R ≅ N`. -/
def tailIso {X Y Z : Scheme.{u}} (g : Y ⟶ Z) (c : Z ⟶ X) (d : Y ⟶ X) (hcd : g ≫ c = d)
    {R N : Y.Modules} (e : R ≅ N) :
    (Scheme.Modules.pushforward c).obj ((Scheme.Modules.pushforward g).obj R) ≅
      (Scheme.Modules.pushforward d).obj N :=
  (Scheme.Modules.pushforwardComp g c).app R ≪≫
    (Scheme.Modules.pushforwardCongr hcd).app R ≪≫
    (Scheme.Modules.pushforward d).mapIso e

/-- On sections over `V`, `tailIso` is `e` over `d⁻¹V`. -/
theorem tailIso_hom_val_app {X Y Z : Scheme.{u}} (g : Y ⟶ Z) (c : Z ⟶ X) (d : Y ⟶ X)
    (hcd : g ≫ c = d) {R N : Y.Modules} (e : R ≅ N) (V : X.Opens)
    (y : ((Scheme.Modules.pushforward c).obj
      ((Scheme.Modules.pushforward g).obj R)).val.obj (op V)) :
    (tailIso g c d hcd e).hom.val.app (op V) y =
      e.hom.val.app (op (d ⁻¹ᵁ V))
        (R.val.map (eqToHom (show d ⁻¹ᵁ V = g ⁻¹ᵁ (c ⁻¹ᵁ V) from hcd ▸ rfl)).op y) :=
  rfl

/-- On sections over `V`, `tailIso` is the restriction along any inclusion `d⁻¹V ⟶ g⁻¹(c⁻¹V)`
followed by `e`. -/
theorem tailIso_hom_val_app_of {X Y Z : Scheme.{u}} (g : Y ⟶ Z) (c : Z ⟶ X) (d : Y ⟶ X)
    (hcd : g ≫ c = d) {R N : Y.Modules} (e : R ≅ N) (V : X.Opens)
    (i : d ⁻¹ᵁ V ⟶ g ⁻¹ᵁ (c ⁻¹ᵁ V))
    (y : ((Scheme.Modules.pushforward c).obj
      ((Scheme.Modules.pushforward g).obj R)).val.obj (op V)) :
    (tailIso g c d hcd e).hom.val.app (op V) y =
      e.hom.val.app (op (d ⁻¹ᵁ V)) (R.val.map i.op y) :=
  (tailIso_hom_val_app g c d hcd e V y).trans
    (congrArg (e.hom.val.app (op (d ⁻¹ᵁ V)))
      (by obtain rfl : i = eqToHom (show d ⁻¹ᵁ V = g ⁻¹ᵁ (c ⁻¹ᵁ V) from hcd ▸ rfl) :=
            Subsingleton.elim _ _
          rfl))

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

section Nested

variable (W U : S.Opens) (h : W ≤ U) (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- For affine opens `W ⊆ U`, the open immersion `Proj A(W) ⟶ Proj A(U)` followed by the one of
`Proj A(U)` into the relative `Proj` is that of `Proj A(W)`. -/
theorem projInclusionMap_comp_chart :
    projInclusionMap A W U h hW hU ≫ (relativeProj A).chart U hU = (relativeProj A).chart W hW :=
  (relativeProj A).chart_transition W U h hW hU

/-- The preimage in `Proj A(W)` of an open of the relative `Proj` is the preimage of its preimage in
`Proj A(U)`. -/
theorem chart_preimage_eq (V : (relativeProj A).scheme.Opens) :
    (relativeProj A).chart W hW ⁻¹ᵁ V
      = projInclusionMap A W U h hW hU ⁻¹ᵁ ((relativeProj A).chart U hU ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, projInclusionMap_comp_chart A W U h hW hU]

/-- If `V` lies over `W`, the image in `Proj A(U)` of the preimage of `V` in `Proj A(W)` is the
preimage of `V` in `Proj A(U)`. -/
theorem image_preimage_chart (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    projInclusionMap A W U h hW hU ''ᵁ ((relativeProj A).chart W hW ⁻¹ᵁ V)
      = (relativeProj A).chart U hU ⁻¹ᵁ V := by
  have hrange : (relativeProj A).chart U hU ⁻¹ᵁ V
      ≤ (projInclusionMap A W U h hW hU).opensRange := by
    rw [RelativeProjMapDomain.opensRange_projInclusionMap]
    intro x hx
    have hx2 : (relativeProj A).toBase ((relativeProj A).chart U hU x) ∈ W := hV hx
    rwa [RelativeProjMapDomain.toBase_chart_apply] at hx2
  rw [chart_preimage_eq A W U h hW hU V,
    Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hrange]

/-- If `V` lies over `W`, the preimage of `V` in `Proj A(U)` is contained in the image of `Proj
A(W)`. -/
theorem image_preimage_preimage_chart (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    projInclusionMap A W U h hW hU ''ᵁ (projInclusionMap A W U h hW hU ⁻¹ᵁ
        ((relativeProj A).chart U hU ⁻¹ᵁ V))
      = (relativeProj A).chart U hU ⁻¹ᵁ V := by
  rw [← chart_preimage_eq A W U h hW hU V]
  exact image_preimage_chart A W U h hW hU V hV

/-- The isomorphism of the restriction of `𝒪(n)` from `Proj A(U)` to `Proj A(W)` with `𝒪(n)`. -/
def restrictTwistIso (n : ℤ) :
    (Scheme.Modules.restrictFunctor (projInclusionMap A W U h hW hU)).obj
        (twistingSheaf (A.grading U) n) ≅
      twistingSheaf (A.grading W) n :=
  (Scheme.Modules.restrictFunctorIsoPullback (projInclusionMap A W U h hW hU)).app
      (twistingSheaf (A.grading U) n) ≪≫
    ProjInclusionTwist.projInclusionTwistIso A W U h hW hU n

/-- The direct image on the relative `Proj` of the morphism from `𝒪(n)` on `Proj A(U)` to the direct
image of its restriction to `Proj A(W)`. -/
def pushNestedUnit (n : ℤ) :
    (Scheme.Modules.pushforward ((relativeProj A).chart U hU)).obj
        (twistingSheaf (A.grading U) n) ⟶
      (Scheme.Modules.pushforward ((relativeProj A).chart U hU)).obj
        ((Scheme.Modules.pushforward (projInclusionMap A W U h hW hU)).obj
          ((Scheme.Modules.restrictFunctor (projInclusionMap A W U h hW hU)).obj
            (twistingSheaf (A.grading U) n))) :=
  (Scheme.Modules.pushforward ((relativeProj A).chart U hU)).map
    ((Scheme.Modules.restrictAdjunction (projInclusionMap A W U h hW hU)).unit.app
      (twistingSheaf (A.grading U) n))

/-- The isomorphism from the direct image of the restriction of `𝒪(n)` to `Proj A(W)` to the direct
image of `𝒪(n)` on `Proj A(W)`. -/
def pushNestedTail (n : ℤ) :
    (Scheme.Modules.pushforward ((relativeProj A).chart U hU)).obj
        ((Scheme.Modules.pushforward (projInclusionMap A W U h hW hU)).obj
          ((Scheme.Modules.restrictFunctor (projInclusionMap A W U h hW hU)).obj
            (twistingSheaf (A.grading U) n))) ≅
      (Scheme.Modules.pushforward ((relativeProj A).chart W hW)).obj
        (twistingSheaf (A.grading W) n) :=
  tailIso (projInclusionMap A W U h hW hU) ((relativeProj A).chart U hU)
    ((relativeProj A).chart W hW) (projInclusionMap_comp_chart A W U h hW hU)
    (restrictTwistIso A W U h hW hU n)

/-- On sections over `V`, the isomorphism `pushNestedTail` is a restriction followed by
`restrictTwistIso`. -/
theorem pushNestedTail_hom_val_app (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (i : (relativeProj A).chart W hW ⁻¹ᵁ V ⟶
      projInclusionMap A W U h hW hU ⁻¹ᵁ ((relativeProj A).chart U hU ⁻¹ᵁ V))
    (y : ((Scheme.Modules.pushforward ((relativeProj A).chart U hU)).obj
      ((Scheme.Modules.pushforward (projInclusionMap A W U h hW hU)).obj
        ((Scheme.Modules.restrictFunctor (projInclusionMap A W U h hW hU)).obj
          (twistingSheaf (A.grading U) n)))).val.obj (op V)) :
    (pushNestedTail A W U h hW hU n).hom.val.app (op V) y =
      (restrictTwistIso A W U h hW hU n).hom.val.app
          (op ((relativeProj A).chart W hW ⁻¹ᵁ V))
        (((Scheme.Modules.restrictFunctor (projInclusionMap A W U h hW hU)).obj
          (twistingSheaf (A.grading U) n)).val.map i.op y) := by
  rw [pushNestedTail]
  exact tailIso_hom_val_app_of (projInclusionMap A W U h hW hU) ((relativeProj A).chart U hU)
    ((relativeProj A).chart W hW) (projInclusionMap_comp_chart A W U h hW hU)
    (restrictTwistIso A W U h hW hU n) V i y

/-- The morphism from the direct image of `𝒪(n)` on `Proj A(U)` to that of `𝒪(n)` on `Proj A(W)`, on
the relative `Proj`, for affine opens `W ⊆ U`. -/
def pushNested (n : ℤ) :
    (Scheme.Modules.pushforward ((relativeProj A).chart U hU)).obj
        (twistingSheaf (A.grading U) n) ⟶
      (Scheme.Modules.pushforward ((relativeProj A).chart W hW)).obj
        (twistingSheaf (A.grading W) n) :=
  pushNestedUnit A W U h hW hU n ≫ (pushNestedTail A W U h hW hU n).hom

/-- The morphism `pushNestedUnit` is an isomorphism on sections over every open which lies over `W`.
-/
theorem isIso_app_pushNestedUnit (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    IsIso ((pushNestedUnit A W U h hW hU n).app V) :=
  isIso_app_map_restrictUnit _ _ _ _ (image_preimage_preimage_chart A W U h hW hU V hV)

/-- On sections, `pushNested` is `pushNestedUnit` followed by `pushNestedTail`. -/
theorem pushNested_app (n : ℤ) (V : (relativeProj A).scheme.Opens) :
    (pushNested A W U h hW hU n).app V
      = (pushNestedUnit A W U h hW hU n).app V
        ≫ (pushNestedTail A W U h hW hU n).hom.app V :=
  Scheme.Modules.Hom.comp_app _ _

/-- The morphism `pushNested` is an isomorphism on sections over every open which lies over `W`. -/
theorem isIso_app_pushNested (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    IsIso ((pushNested A W U h hW hU n).app V) := by
  have := isIso_app_pushNestedUnit A W U h hW hU n V hV
  rw [pushNested_app]
  infer_instance

/-- The morphism `pushNested` is bijective on sections over every open which lies over `W`. -/
theorem bijective_pushNested (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    Function.Bijective ((pushNested A W U h hW hU n).val.app (op V)).hom :=
  have := isIso_app_pushNested A W U h hW hU n V hV
  bijective_val_app_of_isIso (pushNested A W U h hW hU n) V

/-- For affine opens `W ⊆ U` of the base, the isomorphism over `W` between the direct images of the
`n`-th twists on `Proj A(U)` and `Proj A(W)` [Stacks, Tag 01NO]. -/
def cmpNested (n : ℤ) :
    TopCat.Sheaf.LocalModuleEquiv
      (pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) n))
      (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n))
      ((relativeProj A).toBase ⁻¹ᵁ W) :=
  localModuleEquivOfBijective (pushNested A W U h hW hU n).val
    ((relativeProj A).toBase ⁻¹ᵁ W) (bijective_pushNested A W U h hW hU n)

/-- On sections, `cmpNested` is `pushNested`. -/
@[simp]
theorem cmpNested_app (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (s : (pushforwardVal ((relativeProj A).chart U hU)
      (twistingSheaf (A.grading U) n)).obj (op V)) :
    (cmpNested A W U h hW hU n).app V hV s = (pushNested A W U h hW hU n).val.app (op V) s :=
  localModuleEquivOfBijective_app _ _ _ V hV s

end Nested

end DCAG.AlgebraicGeometry.ChartTransRelativeProj

end
