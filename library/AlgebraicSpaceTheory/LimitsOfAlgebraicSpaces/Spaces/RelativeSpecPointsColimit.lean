/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeSpecPointsColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecPoints

/-!
# The functor of points of the relative spectrum turns colimits of algebras into limits

Let `X` be an algebraic space over `S` and `𝒜` a sheaf of commutative `𝒪_X`-algebras on its small
étale site. A point of the relative spectrum of `𝒜` with values in `T` is a point `x ∈ X(T)` with a
morphism of `𝒪_X`-algebras `𝒜 ⟶ x_* 𝒪_T`. This functor of points takes a colimit of algebras over a
connected index to a limit of presheaves.

## Main definitions

* `AlgebraicGeometry.Space.RelativeSpecPoint.comap`: the point `(x, a ≫ α)` of the relative spectrum
  of `𝒜₁` attached to a point `(x, α)` of the relative spectrum of `𝒜₂` and a morphism
  `a : 𝒜₁ ⟶ 𝒜₂`.
* `AlgebraicGeometry.Space.relativeSpecPointsMap`: the morphism of relative spectra induced by a
  morphism of algebras `a : 𝒜₁ ⟶ 𝒜₂`: it sends a point `(x, α)` of `\underline{Spec}_X(𝒜₂)` to the
  point `(x, a ≫ α)` of `\underline{Spec}_X(𝒜₁)`.
* `AlgebraicGeometry.Space.isLimitMapConeRelativeSpecPointsFunctor`: the relative spectrum carries a
  colimit of algebra sheaves over a connected index to a limit of presheaves on the big fppf site.

## Main results

* `AlgebraicGeometry.Space.relativeSpecPointsMap_comp_π`: the morphism of relative spectra induced
  by a morphism of algebras lies over `X`.

## References

* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 09YC](https://stacks.math.columbia.edu/tag/09YC)
* [Stacks Project, Tag 0GUM](https://stacks.math.columbia.edu/tag/0GUM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X : AlgebraicSpaces B S hS}

/-! ### Precomposition with a morphism of algebras -/

section Comap

variable {B S hS}

/-- The point `(x, a ≫ α)` of the relative spectrum of `𝒜₁` attached to a point `(x, α)` of the
relative spectrum of `𝒜₂` and a morphism `a : 𝒜₁ ⟶ 𝒜₂`. -/
def RelativeSpecPoint.comap {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2} (a : A₁ ⟶ A₂)
    {T : BigFppfOver B S hS} (p : RelativeSpecPoint B S hS A₂ T) :
    RelativeSpecPoint B S hS A₁ T :=
  ⟨p.pt, a ≫ p.hom⟩

/-- Precomposition with a morphism of algebras keeps the underlying point of `X`. -/
@[simp]
theorem RelativeSpecPoint.comap_pt {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2} (a : A₁ ⟶ A₂)
    {T : BigFppfOver B S hS} (p : RelativeSpecPoint B S hS A₂ T) : (p.comap a).pt = p.pt :=
  rfl

/-- Precomposing the point `(x, α)` with `a` gives the point `(x, a ≫ α)`. -/
theorem RelativeSpecPoint.comap_mk {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2} (a : A₁ ⟶ A₂)
    {T : BigFppfOver B S hS} (x : X.1.obj (op T))
    (α : A₂ ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x)) :
    (⟨x, α⟩ : RelativeSpecPoint B S hS A₂ T).comap a = ⟨x, a ≫ α⟩ :=
  rfl

/-- Precomposition with the identity morphism of algebras is the identity. -/
@[simp]
theorem RelativeSpecPoint.comap_id {A : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    {T : BigFppfOver B S hS} (p : RelativeSpecPoint B S hS A T) : p.comap (𝟙 A) = p := by
  obtain ⟨x, α⟩ := p
  simp only [RelativeSpecPoint.comap, Category.id_comp]

/-- Precomposition with a composite `a ≫ b` is precomposition with `b` followed by precomposition
with `a`. -/
theorem RelativeSpecPoint.comap_comp {A₁ A₂ A₃ : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) {T : BigFppfOver B S hS} (p : RelativeSpecPoint B S hS A₃ T) :
    p.comap (a ≫ b) = (p.comap b).comap a := by
  obtain ⟨x, α⟩ := p
  simp only [RelativeSpecPoint.comap, Category.assoc]

/-- Precomposition with a morphism of algebras commutes with the composite with a map of direct
images. -/
theorem compPushforwardAlgebraMap_comp_left {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    (a : A₁ ⟶ A₂) {P Q : Over X} (α : A₂ ⟶ pushforwardAlgebra B S hS P) (f : Q ⟶ P) :
    compPushforwardAlgebraMap B S hS (a ≫ α) f = a ≫ compPushforwardAlgebraMap B S hS α f := by
  rw [compPushforwardAlgebraMap_def, compPushforwardAlgebraMap_def, Category.assoc]

/-- The point with morphism of algebras `compPushforwardAlgebraMap (a ≫ α) f` is the point with
morphism `a ≫ compPushforwardAlgebraMap α f`. -/
theorem RelativeSpecPoint.mk_compPushforwardAlgebraMap_comp_left
    {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2} (a : A₁ ⟶ A₂) {T : BigFppfOver B S hS}
    {y : X.1.obj (op T)} {P : Over X} (α : A₂ ⟶ pushforwardAlgebra B S hS P)
    (f : specPointOver B S hS T y ⟶ P) :
    (⟨y, compPushforwardAlgebraMap B S hS (a ≫ α) f⟩ : RelativeSpecPoint B S hS A₁ T) =
      ⟨y, a ≫ compPushforwardAlgebraMap B S hS α f⟩ := by
  rw [compPushforwardAlgebraMap_comp_left]

/-- Precomposition with a morphism of algebras commutes with the pullback of points along a morphism
of the site. -/
theorem RelativeSpecPoint.map_comap {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2} (a : A₁ ⟶ A₂)
    {T T' : BigFppfOver B S hS} (g : T' ⟶ T) (p : RelativeSpecPoint B S hS A₂ T) :
    (p.comap a).map B S hS g = (p.map B S hS g).comap a := by
  obtain ⟨x, α⟩ := p
  rw [RelativeSpecPoint.comap_mk, RelativeSpecPoint.map_mk, RelativeSpecPoint.map_mk,
    RelativeSpecPoint.comap_mk]
  exact RelativeSpecPoint.mk_compPushforwardAlgebraMap_comp_left a α (specPointOverMap B S hS g x)

/-- Two points of the relative spectrum with the same underlying point of `X` are equal if their
morphisms of algebras are. -/
theorem RelativeSpecPoint.ext_of_pt_eq {A : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    {T : BigFppfOver B S hS} {x : X.1.obj (op T)}
    {α β : A ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x)}
    (h : (⟨x, α⟩ : RelativeSpecPoint B S hS A T) = ⟨x, β⟩) : α = β :=
  eq_of_heq (RelativeSpecPoint.mk.inj h).2

/-- Every point of the relative spectrum whose underlying point of `X` is `x` is of the form
`(x, β)`. -/
theorem RelativeSpecPoint.exists_eq_mk {A : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    {T : BigFppfOver B S hS} (p : RelativeSpecPoint B S hS A T) {x : X.1.obj (op T)}
    (h : p.pt = x) :
    ∃ β : A ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x), p = ⟨x, β⟩ := by
  obtain ⟨y, α⟩ := p
  subst h
  exact ⟨α, rfl⟩

/-- If `p = (x, α)` and `p.comap f = (x, γ)`, then `f ≫ α = γ`. -/
private theorem comp_eq_of_comap_eq_mk {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    {T : BigFppfOver B S hS} {p : RelativeSpecPoint B S hS A₂ T} {x : X.1.obj (op T)}
    {α : A₂ ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x)} (hp : p = ⟨x, α⟩)
    {f : A₁ ⟶ A₂} {γ : A₁ ⟶ pushforwardAlgebra B S hS (specPointOver B S hS T x)}
    (h : p.comap f = ⟨x, γ⟩) : f ≫ α = γ :=
  RelativeSpecPoint.ext_of_pt_eq ((congrArg (RelativeSpecPoint.comap f) hp.symm).trans h)

end Comap

/-! ### Functoriality of the relative spectrum in the algebra -/

section Functoriality

/-- The morphism of relative spectra induced by a morphism of algebras `a : 𝒜₁ ⟶ 𝒜₂`: it sends a
point `(x, α)` of `\underline{Spec}_X(𝒜₂)` to the point `(x, a ≫ α)` of `\underline{Spec}_X(𝒜₁)`. -/
def relativeSpecPointsMap {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2} (a : A₁ ⟶ A₂) :
    relativeSpecPoints B S hS A₂ ⟶ relativeSpecPoints B S hS A₁ where
  app T := ↾fun p ↦ (relativeSpecPointsEquiv B S hS A₁ T.unop).symm
    ((relativeSpecPointsEquiv B S hS A₂ T.unop p).comap a)
  naturality T T' g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply (relativeSpecPointsEquiv B S hS A₁ T'.unop).injective
    have h₁ := relativeSpecPointsEquiv_map B S hS A₁ g.unop
      ((relativeSpecPointsEquiv B S hS A₁ T.unop).symm
        ((relativeSpecPointsEquiv B S hS A₂ T.unop p).comap a))
    rw [Equiv.apply_symm_apply] at h₁
    change relativeSpecPointsEquiv B S hS A₁ T'.unop
        ((relativeSpecPointsEquiv B S hS A₁ T'.unop).symm
          ((relativeSpecPointsEquiv B S hS A₂ T'.unop
            ((relativeSpecPoints B S hS A₂).map g.unop.op p)).comap a)) =
      relativeSpecPointsEquiv B S hS A₁ T'.unop ((relativeSpecPoints B S hS A₁).map g.unop.op
        ((relativeSpecPointsEquiv B S hS A₁ T.unop).symm
          ((relativeSpecPointsEquiv B S hS A₂ T.unop p).comap a)))
    rw [Equiv.apply_symm_apply, h₁, relativeSpecPointsEquiv_map B S hS A₂ g.unop p,
      RelativeSpecPoint.map_comap]

/-- The morphism of relative spectra of a morphism of algebras `a : A₁ ⟶ A₂` sends a point, that is
a morphism of algebras on `A₂`, to its composite with `a`. -/
theorem relativeSpecPointsEquiv_relativeSpecPointsMap_app
    {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2} (a : A₁ ⟶ A₂) (T : BigFppfOver B S hS)
    (p : (relativeSpecPoints B S hS A₂).obj (op T)) :
    relativeSpecPointsEquiv B S hS A₁ T ((relativeSpecPointsMap B S hS a).app (op T) p) =
      (relativeSpecPointsEquiv B S hS A₂ T p).comap a :=
  Equiv.apply_symm_apply _ _

/-- The morphism of relative spectra induced by a morphism of algebras lies over `X`. -/
@[reassoc (attr := simp)]
theorem relativeSpecPointsMap_comp_π {A₁ A₂ : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    (a : A₁ ⟶ A₂) :
    relativeSpecPointsMap B S hS a ≫ relativeSpecPointsπ B S hS A₁ =
      relativeSpecPointsπ B S hS A₂ := by
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  change (relativeSpecPointsπ B S hS A₁).app T ((relativeSpecPointsMap B S hS a).app T p) =
    (relativeSpecPointsπ B S hS A₂).app T p
  exact (relativeSpecPointsπ_app B S hS A₁ T.unop _).trans
    ((congrArg RelativeSpecPoint.pt
      (relativeSpecPointsEquiv_relativeSpecPointsMap_app B S hS a T.unop p)).trans
      (relativeSpecPointsπ_app B S hS A₂ T.unop p).symm)

/-- The morphism of relative spectra induced by the identity of an algebra is the identity. -/
theorem relativeSpecPointsMap_id (A : AlgebraSheaf.{u, u} B S hS X.1 X.2) :
    relativeSpecPointsMap B S hS (𝟙 A) = 𝟙 _ := by
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  apply (relativeSpecPointsEquiv B S hS A T.unop).injective
  exact (relativeSpecPointsEquiv_relativeSpecPointsMap_app B S hS (𝟙 A) T.unop p).trans
    (RelativeSpecPoint.comap_id _)

/-- The morphism of relative spectra induced by a composite `a ≫ b` of morphisms of algebras is the
composite of the morphisms induced by `b` and by `a`. -/
theorem relativeSpecPointsMap_comp {A₁ A₂ A₃ : AlgebraSheaf.{u, u} B S hS X.1 X.2}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) :
    relativeSpecPointsMap B S hS (a ≫ b) =
      relativeSpecPointsMap B S hS b ≫ relativeSpecPointsMap B S hS a := by
  refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  apply (relativeSpecPointsEquiv B S hS A₁ T.unop).injective
  change relativeSpecPointsEquiv B S hS A₁ T.unop ((relativeSpecPointsMap B S hS (a ≫ b)).app T p) =
    relativeSpecPointsEquiv B S hS A₁ T.unop ((relativeSpecPointsMap B S hS a).app T
      ((relativeSpecPointsMap B S hS b).app T p))
  rw [relativeSpecPointsEquiv_relativeSpecPointsMap_app,
    relativeSpecPointsEquiv_relativeSpecPointsMap_app,
    relativeSpecPointsEquiv_relativeSpecPointsMap_app, RelativeSpecPoint.comap_comp]

variable (X) in
/-- The relative spectrum as a functor of the algebra, `𝒜 ↦ \underline{Spec}_X(𝒜)`, out of the
opposite of the category of algebra sheaves on `X` into the presheaves on the big fppf site. -/
@[simps]
def relativeSpecPointsFunctor :
    (AlgebraSheaf.{u, u} B S hS X.1 X.2)ᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  obj A := relativeSpecPoints B S hS A.unop
  map a := relativeSpecPointsMap B S hS a.unop
  map_id A := relativeSpecPointsMap_id B S hS A.unop
  map_comp a b := relativeSpecPointsMap_comp B S hS b.unop a.unop

end Functoriality

/-! ### Colimits of algebras go to limits of relative spectra -/

section Limit

variable {J : Type*} [Category J] {D : J ⥤ AlgebraSheaf.{u, u} B S hS X.1 X.2}

/-- Let `𝒜` be the colimit of a connected system of algebras `𝒜_j`. A compatible family of points of
the relative spectra of the `𝒜_j` comes from exactly one point of the relative spectrum of `𝒜`. -/
theorem existsUnique_comap_ι_eq [IsConnected J] {c : Cocone D} (hc : IsColimit c)
    {T : BigFppfOver B S hS} (q : ∀ j, RelativeSpecPoint B S hS (D.obj j) T)
    (hq : ∀ {j k : J} (φ : j ⟶ k), (q k).comap (D.map φ) = q j) :
    ∃! p : RelativeSpecPoint B S hS c.pt T, ∀ j, p.comap (c.ι.app j) = q j := by
  have hpt : ∀ j k : J, (q j).pt = (q k).pt :=
    constant_of_preserves_morphisms (fun j ↦ (q j).pt) fun _ _ φ ↦
      (congrArg RelativeSpecPoint.pt (hq φ)).symm
  let j₀ : J := Classical.arbitrary J
  choose β hβ using fun j : J ↦ (q j).exists_eq_mk (hpt j j₀)
  let γ : Cocone D :=
    { pt := pushforwardAlgebra B S hS (specPointOver B S hS T (q j₀).pt)
      ι := { app := β
             naturality := fun j k φ ↦ (comp_eq_of_comap_eq_mk (hβ k)
               ((hq φ).trans (hβ j))).trans (Category.comp_id _).symm } }
  refine ⟨⟨(q j₀).pt, hc.desc γ⟩, fun j ↦ ?_, fun p hp ↦ ?_⟩
  · rw [RelativeSpecPoint.comap_mk, hc.fac γ j, hβ j]
  · obtain ⟨α, rfl⟩ := p.exists_eq_mk (x := (q j₀).pt)
      ((RelativeSpecPoint.comap_pt (c.ι.app j₀) p).symm.trans (congrArg _ (hp j₀)))
    rw [hc.hom_ext fun j ↦ (comp_eq_of_comap_eq_mk rfl ((hp j).trans (hβ j))).trans
      (hc.fac γ j).symm]

/-- The relative spectrum carries a colimit of algebras over a connected index to a limit of sets on
the sections over each object `T` of the site. -/
theorem nonempty_isLimit_evaluation_mapCone_relativeSpecPointsFunctor [IsConnected J]
    {c : Cocone D} (hc : IsColimit c) (T : BigFppfOver B S hS) :
    Nonempty (IsLimit (((evaluation _ (Type u)).obj (op T)).mapCone
      ((relativeSpecPointsFunctor B S hS X).mapCone c.op))) := by
  rw [Types.isLimit_iff]
  intro s hs
  obtain ⟨p, hp, hup⟩ := existsUnique_comap_ι_eq B S hS hc
    (fun j ↦ relativeSpecPointsEquiv B S hS (D.obj j) T (s (op j))) fun φ ↦
      (relativeSpecPointsEquiv_relativeSpecPointsMap_app B S hS (D.map φ) T _).symm.trans
        (congrArg _ (hs φ.op))
  have hval (y : (relativeSpecPoints B S hS c.pt).obj (op T)) (j : J) :=
    relativeSpecPointsEquiv_relativeSpecPointsMap_app B S hS (c.ι.app j) T y
  refine ⟨(relativeSpecPointsEquiv B S hS c.pt T).symm p, fun ⟨j⟩ ↦ ?_, fun y hy ↦ ?_⟩
  · refine (relativeSpecPointsEquiv B S hS (D.obj j) T).injective ((hval _ j).trans ?_)
    exact (congrArg (RelativeSpecPoint.comap (c.ι.app j)) (Equiv.apply_symm_apply _ _)).trans (hp j)
  · exact (Equiv.eq_symm_apply _).2
      (hup _ fun j ↦ (hval y j).symm.trans (congrArg _ (hy (op j))))

/-- The relative spectrum carries a colimit of algebra sheaves over a connected index to a limit of
presheaves on the big fppf site. -/
def isLimitMapConeRelativeSpecPointsFunctor [IsConnected J] {c : Cocone D} (hc : IsColimit c) :
    IsLimit ((relativeSpecPointsFunctor B S hS X).mapCone c.op) :=
  evaluationJointlyReflectsLimits _ fun T ↦
    (nonempty_isLimit_evaluation_mapCone_relativeSpecPointsFunctor B S hS hc T.unop).some

end Limit

end AlgebraicGeometry.Space

end
