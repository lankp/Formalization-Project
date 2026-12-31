/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesRestrict
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionBaseChangeTransport
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# The functor of quadruples

The restriction maps make the sets `F(T)` of quadruples,
`AlgebraicGeometry.Space.GradedAlgebraPoints.F`, into a functor (Stacks 084A). For a point `g : Z ⟶
X`, the elements of `F(T)` over `g ∘ t` are the quadruples of the graded algebra `g^*𝒜` over `t : T
⟶ Z`.

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.fibreToF`: an element of `F(T)` over `g ∘ t` as
  a quadruple of `g^*𝒜` over `t`.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.functor`: the functor `F`.

## Main results

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.fibreToF_injective`: `fibreToF` is injective.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.fibreToF_fibreRestrict`: `fibreToF` commutes
  with restriction.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

namespace GradedAlgebraRestriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {r : GradedAlgebraPoints B S hS X} (ρ : GradedAlgebraRestriction r)

/-! ### Quadruples over a scheme point -/

/-- An element of `F(T)` over `f = g ∘ t`, as a quadruple of the graded algebra `g^*𝒜` over
`t : T ⟶ Z`. -/
def fibreToF {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))) :
    F (r.algebra Z g) ((BigFppfOver.toScheme B S hS).obj T) :=
  F.baseChangeUp ((BigFppfOver.toScheme B S hS).map t) (r.algebra Z g)
    ((F.algebraTransportEquiv (ρ.restrict t g f hf) (ρ.isIso_restrict_app t g f hf) _).symm
      ⟨𝟙 _, q⟩)

/-- The image under `fibreToF` lies over `t`. -/
@[simp] theorem fibreToF_fst {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))) :
    (ρ.fibreToF g t f hf q).1 = (BigFppfOver.toScheme B S hS).map t :=
  rfl

/-- The map `fibreToF` is injective. -/
theorem fibreToF_injective {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (t : T ⟶ Z)
    (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f) :
    Function.Injective (ρ.fibreToF g t f hf) := by
  intro a b h
  have h1 := F.baseChangeUp_injective ((BigFppfOver.toScheme B S hS).map t) h
  have h2 : (⟨𝟙 _, a⟩ : F (r.algebra T f) ((BigFppfOver.toScheme B S hS).obj T)) = ⟨𝟙 _, b⟩ :=
    (F.algebraTransportEquiv (ρ.restrict t g f hf) (ρ.isIso_restrict_app t g f hf) _).symm.injective
      (Sigma.ext rfl (heq_of_eq h1))
  exact eq_of_heq (Sigma.mk.inj h2).2

/-- Equal morphisms `t` give equal maps `fibreToF`. -/
theorem fibreToF_congr {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) {t t' : T ⟶ Z}
    (ht : t = t') (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f)
    (hf' : yoneda.map t' ≫ g = f)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))) :
    ρ.fibreToF g t f hf q = ρ.fibreToF g t' f hf' q := by
  subst ht
  rfl

/-- The restriction of a class of quadruples, in terms of the pullback and the base change of
quadruples on schemes. -/
theorem sigma_fibreRestrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X)
    (f' : yoneda.obj T' ⟶ X) (hf : yoneda.map τ ≫ f = f')
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))) :
    (⟨𝟙 _, ρ.fibreRestrict τ f f' hf q⟩ :
        F (r.algebra T' f') ((BigFppfOver.toScheme B S hS).obj T')) =
      F.algebraTransport (ρ.restrict τ f f' hf) (ρ.isIso_restrict_app τ f f' hf)
        (F.baseChangeDownQ ((BigFppfOver.toScheme B S hS).map τ) (r.algebra T f) (𝟙 _)
          (F.pullback ((BigFppfOver.toScheme B S hS).map τ)
            (⟨𝟙 _, q⟩ : F (r.algebra T f) ((BigFppfOver.toScheme B S hS).obj T))).2) := by
  induction q using Quot.ind with
  | _ P => rfl

/-- If the class `q` of quadruples is the transport of `v` along the comparison, then `fibreToF`
maps it to the base change of `v`. -/
theorem fibreToF_eq {Z T : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (t : T ⟶ Z) (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f)))
    {v : F (baseAlgebra ((BigFppfOver.toScheme B S hS).map t) (r.algebra Z g))
      ((BigFppfOver.toScheme B S hS).obj T)}
    (hv : (⟨𝟙 _, q⟩ : F (r.algebra T f) _) =
      F.algebraTransport (ρ.restrict t g f hf) (ρ.isIso_restrict_app t g f hf) v) :
    ρ.fibreToF g t f hf q =
      F.baseChangeUp ((BigFppfOver.toScheme B S hS).map t) (r.algebra Z g) v := by
  rw [fibreToF, hv]
  exact congrArg _ ((F.algebraTransportEquiv _ _ _).symm_apply_apply v)

/-- If the pullback along `τ` of the class `q` of quadruples is the transport of `y` along the
comparison, then the pullback of its image under `fibreToF` is the base change of `y`. -/
private theorem pullback_fibreToF_eq {Z T T' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (t : T ⟶ Z) (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X) (hf : yoneda.map t ≫ g = f)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f)))
    {y : F (baseAlgebra ((BigFppfOver.toScheme B S hS).map t) (r.algebra Z g))
      ((BigFppfOver.toScheme B S hS).obj T')}
    (hy : F.pullback ((BigFppfOver.toScheme B S hS).map τ) (⟨𝟙 _, q⟩ : F (r.algebra T f) _) =
      F.algebraTransport (ρ.restrict t g f hf) (ρ.isIso_restrict_app t g f hf) y) :
    F.pullback ((BigFppfOver.toScheme B S hS).map τ) (ρ.fibreToF g t f hf q) =
      F.baseChangeUp ((BigFppfOver.toScheme B S hS).map t) (r.algebra Z g) y := by
  rw [fibreToF, ← F.baseChangeUp_pullback]
  congr 1
  exact (F.algebraTransport_pullback _ _ ((BigFppfOver.toScheme B S hS).map τ) _).symm.trans
    ((congrArg (F.algebraTransport (unitalHomInverse (ρ.restrict t g f hf)
      (ρ.isIso_restrict_app t g f hf)) (isIso_unitalHomInverse_app _ _)) hy).trans
      ((F.algebraTransportEquiv _ _ _).symm_apply_apply _))

/-- The map `fibreToF` commutes with the restriction along `τ : T' ⟶ T`. -/
theorem fibreToF_fibreRestrict {Z T T' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (t : T ⟶ Z) (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X) (f' : yoneda.obj T' ⟶ X)
    (hf : yoneda.map t ≫ g = f) (hf' : yoneda.map τ ≫ f = f')
    (hf'' : yoneda.map (τ ≫ t) ≫ g = f')
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))) :
    ρ.fibreToF g (τ ≫ t) f' hf'' (ρ.fibreRestrict τ f f' hf' q) =
      F.pullback ((BigFppfOver.toScheme B S hS).map τ) (ρ.fibreToF g t f hf q) := by
  set φ := BigFppfOver.toScheme B S hS
  set Θ := baseAlgebraCompHomOf (r.algebra Z g) (φ.map τ) (φ.map t) (φ.map (τ ≫ t))
    (φ.map_comp τ t).symm
  -- the comparison `τ^*(f^*𝒜) ⟶ (τ ≫ t)^*(g^*𝒜)`
  set Ψ := (baseAlgebraMapHom (φ.map τ) (ρ.restrict t g f hf)).comp Θ
  have hΨiso : ∀ n : ℤ, IsIso (Ψ.app n) := fun n ↦ inferInstance
  set p : F (r.algebra T f) (φ.obj T') := F.pullback (φ.map τ) ⟨𝟙 _, q⟩
  set w := F.baseChangeDownQ (φ.map τ) (r.algebra T f) (𝟙 _) p.2 with hw
  set v := (F.algebraTransportEquiv Ψ hΨiso _).symm w
  have hwv : F.algebraTransport Ψ hΨiso v = w :=
    (F.algebraTransportEquiv Ψ hΨiso _).apply_symm_apply w
  have hpw : F.baseChangeUp (φ.map τ) (r.algebra T f) w = p :=
    F.baseChangeUp_baseChangeDownQ (φ.map τ) (r.algebra T f) (𝟙 _) p.2
  have hx : (⟨𝟙 _, ρ.fibreRestrict τ f f' hf' q⟩ : F (r.algebra T' f') (φ.obj T')) =
      F.algebraTransport (ρ.restrict (τ ≫ t) g f' hf'') (ρ.isIso_restrict_app _ g f' hf'') v := by
    rw [ρ.sigma_fibreRestrict τ f f' hf' q, ← hw, ← hwv,
      F.algebraTransport_algebraTransport _ _ _ _ (fun n ↦ inferInstance)]
    congr 1
    exact (ρ.restrict_comp t τ g f f' hf hf' hf'').symm
  have hy : p = F.algebraTransport (ρ.restrict t g f hf) (ρ.isIso_restrict_app t g f hf)
      (F.baseChangeUp (φ.map τ) (baseAlgebra (φ.map t) (r.algebra Z g))
        (F.algebraTransport Θ (fun n ↦ inferInstance) v)) :=
    hpw.symm.trans ((congrArg (F.baseChangeUp (φ.map τ) (r.algebra T f)) (hwv.symm.trans
      (F.algebraTransport_algebraTransport _ _ (fun n ↦ inferInstance)
        (fun n ↦ inferInstance) hΨiso v).symm)).trans
      (F.baseChangeUp_algebraTransport (φ.map τ) (ρ.restrict t g f hf)
        (ρ.isIso_restrict_app t g f hf) _))
  rw [ρ.fibreToF_eq g (τ ≫ t) f' hf'' _ hx, ρ.pullback_fibreToF_eq g t τ f hf q hy,
    F.baseChangeUp_baseChangeUp]

/-! ### The functor laws -/

/-- The restriction along the identity is the identity on the elements of `F(T)` over a point. -/
theorem fibreRestrict_id {T : BigFppfOver B S hS} (f : yoneda.obj T ⟶ X)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))) :
    ρ.fibreRestrict (𝟙 T) f f rfl q = q := by
  apply ρ.fibreToF_injective f (𝟙 T) f rfl
  exact (ρ.fibreToF_congr f (Category.id_comp (𝟙 T)).symm f rfl (by simp) _).trans
    ((ρ.fibreToF_fibreRestrict f (𝟙 T) (𝟙 T) f f rfl rfl (by simp) q).trans (F.pullback_id _))

/-- The restriction along the identity is the identity. -/
theorem FRestrict_id {T : BigFppfOver B S hS} (ξ : r.F T) : ρ.FRestrict (𝟙 T) ξ = ξ := by
  obtain ⟨f, q⟩ := ξ
  exact Sigma.ext rfl (heq_of_eq (ρ.fibreRestrict_id f q))

/-- The restriction along a composite is the composite of the restrictions on the elements of `F(T)`
over a point. -/
theorem fibreRestrict_comp {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T) (τ' : T'' ⟶ T')
    (f : yoneda.obj T ⟶ X)
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))) :
    ρ.fibreRestrict (τ' ≫ τ) f (yoneda.map (τ' ≫ τ) ≫ f) rfl q =
      ρ.fibreRestrict τ' (yoneda.map τ ≫ f) (yoneda.map (τ' ≫ τ) ≫ f) rfl
        (ρ.fibreRestrict τ f (yoneda.map τ ≫ f) rfl q) := by
  apply ρ.fibreToF_injective f ((τ' ≫ τ) ≫ 𝟙 T) (yoneda.map (τ' ≫ τ) ≫ f) (by simp)
  have e1 := ρ.fibreToF_fibreRestrict f (𝟙 T) (τ' ≫ τ) f (yoneda.map (τ' ≫ τ) ≫ f) rfl rfl
    (by simp) q
  have e2 := ρ.fibreToF_fibreRestrict f (τ ≫ 𝟙 T) τ' (yoneda.map τ ≫ f)
    (yoneda.map (τ' ≫ τ) ≫ f) (by simp) rfl (by simp) (ρ.fibreRestrict τ f (yoneda.map τ ≫ f) rfl q)
  have e3 := ρ.fibreToF_fibreRestrict f (𝟙 T) τ f (yoneda.map τ ≫ f) rfl rfl (by simp) q
  exact e1.trans ((F.pullback_comp _ _ _).trans ((congrArg (F.pullback _) e3.symm).trans
    (e2.symm.trans (ρ.fibreToF_congr f (Category.assoc τ' τ (𝟙 T)).symm _ _ _ _))))

/-- The restriction along a composite is the composite of the restrictions. -/
theorem FRestrict_comp {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T) (τ' : T'' ⟶ T')
    (ξ : r.F T) : ρ.FRestrict (τ' ≫ τ) ξ = ρ.FRestrict τ' (ρ.FRestrict τ ξ) := by
  obtain ⟨f, q⟩ := ξ
  exact Sigma.ext rfl (heq_of_eq (ρ.fibreRestrict_comp τ τ' f q))

/-- **Stacks 084A.**  The functor `T ↦ F(T)` on the site. -/
def functor : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1) where
  obj T := r.F T.unop
  map τ := TypeCat.ofHom (ρ.FRestrict τ.unop)
  map_id _T := TypeCat.homEquiv.injective (funext fun ξ ↦ ρ.FRestrict_id ξ)
  map_comp τ τ' := TypeCat.homEquiv.injective (funext fun ξ ↦ ρ.FRestrict_comp τ.unop τ'.unop ξ)

/-- The value of `functor` at `T` is `F(T)`. -/
@[simp] theorem functor_obj (T : (BigFppfOver B S hS)ᵒᵖ) : ρ.functor.obj T = r.F T.unop := rfl

/-- The functor `functor` maps `τ` to the restriction along `τ`. -/
@[simp] theorem functor_map {T T' : (BigFppfOver B S hS)ᵒᵖ} (τ : T ⟶ T') (ξ : r.F T.unop) :
    ρ.functor.map τ ξ = ρ.FRestrict τ.unop ξ := rfl

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
