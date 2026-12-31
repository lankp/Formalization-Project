/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesAlgebraicSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPointsAlgebraicSpace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesSheafLimit

/-!
# The functor of quadruples is an algebraic space

Let the relative Proj of `f^*𝒜` lie in the site for each point `f : T ⟶ X`.  Then the functor `F` of
quadruples has values of the size of the site, `F ×_X Z` is the relative Proj of `g^*𝒜` for each
point `g : Z ⟶ X`, and `F` is an algebraic space if `X` is one (Stacks 084B).

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.relativeProjFunctor`: the functor `F`, by its
  elements with their points of `X`.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.quadrupleSpace`: the functor `F`, as a limit
  over quasi-compact schemes.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.quadrupleRelativeProjPoints`: the relative Proj
  at each scheme point.

## Main results

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.isPullback_projHom`: `Proj_Z(g^*𝒜) = Z ×_X F`.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.isPullback_projComparison`: compatibility with
  base change.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.isAlgebraicSpace_quadrupleSpace`: `F` is an
  algebraic space.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

namespace GradedAlgebraRestriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Â : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
      SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T)}
    (ρ : GradedAlgebraRestriction (GradedAlgebraPoints.ofQuasicoherentFamily Â))
    (hc : ∀ (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X),
      B.Contains (relativeProj (Â T f)).scheme)

/-! ### The size of the values -/

/-- The morphism `T ⟶ Proj_T(f^*𝒜)` over `T` that belongs to an element of `F(T)` over `f`. -/
def limPointToProj {T : BigFppfOver B S hS} (ξ : LimPoint ρ T) :
    Σ f : yoneda.obj T ⟶ X, (T ⟶ projObj Â f (hc T f)) :=
  ⟨ξ.point, (ρ.projEquiv ξ.point (hc T ξ.point) T).symm ⟨(𝟙 T, ξ), by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]⟩⟩

/-- The map `limPointToProj` is injective. -/
theorem limPointToProj_injective (T : BigFppfOver B S hS) :
    Function.Injective (ρ.limPointToProj hc (T := T)) := by
  intro ξ η h
  have h1 : ∀ ζ : LimPoint ρ T, (ρ.projEquiv (ρ.limPointToProj hc ζ).1 (hc T _) T
      (ρ.limPointToProj hc ζ).2).1.2 = ζ := fun ζ ↦
    congrArg (fun p ↦ p.1.2) (Equiv.apply_symm_apply (ρ.projEquiv ζ.point (hc T ζ.point) T) _)
  rw [← h1 ξ, ← h1 η, h]

include hc in
/-- The values of the functor of quadruples are `u`-small. -/
theorem small_limPoint (T : BigFppfOver B S hS) : Small.{u} (LimPoint ρ T) := by
  have : Small.{u} (yoneda.obj T ⟶ X) := small_of_injective yonedaEquiv.injective
  exact small_of_injective (ρ.limPointToProj_injective hc T)

/-! ### The functor with values in `Type u` -/

/-- The functor of quadruples with values in `Type u`. -/
def relativeProjFunctor : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  haveI : FunctorToTypes.Small.{u} ρ.limFunctor := fun T ↦ ρ.small_limPoint hc T.unop
  FunctorToTypes.shrink.{u} ρ.limFunctor

/-- The elements of `relativeProjFunctor` over `T`. -/
def relativeProjFunctorEquiv (T : BigFppfOver B S hS) :
    (ρ.relativeProjFunctor hc).obj (op T) ≃ LimPoint ρ T :=
  haveI := ρ.small_limPoint hc T
  (equivShrink.{u} (LimPoint ρ T)).symm

/-- The bijection `relativeProjFunctorEquiv` commutes with restriction. -/
theorem relativeProjFunctorEquiv_map {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (x : (ρ.relativeProjFunctor hc).obj (op T)) :
    ρ.relativeProjFunctorEquiv hc T' ((ρ.relativeProjFunctor hc).map τ.op x) =
      (ρ.relativeProjFunctorEquiv hc T x).restrict τ := by
  have := ρ.small_limPoint hc T
  have := ρ.small_limPoint hc T'
  exact (equivShrink _).symm_apply_apply _

/-- The morphism `F ⟶ X`, which maps `(d, f, ℒ, ψ)` to `f`. -/
def relativeProjπ : ρ.relativeProjFunctor hc ⟶ X where
  app T := TypeCat.ofHom fun x ↦ yonedaEquiv (ρ.relativeProjFunctorEquiv hc T.unop x).point
  naturality T T' τ := by
    ext x
    change yonedaEquiv (ρ.relativeProjFunctorEquiv hc T'.unop
      ((ρ.relativeProjFunctor hc).map τ.unop.op x)).point = X.map τ (yonedaEquiv _)
    rw [relativeProjFunctorEquiv_map, LimPoint.restrict_point]
    exact (yonedaEquiv_naturality' _ τ).symm

/-- The value of `relativeProjπ`. -/
theorem relativeProjπ_app {T : BigFppfOver B S hS} (x : (ρ.relativeProjFunctor hc).obj (op T)) :
    (ρ.relativeProjπ hc).app (op T) x = yonedaEquiv (ρ.relativeProjFunctorEquiv hc T x).point :=
  rfl

/-! ### The base change to a scheme -/

/-- The morphism `Proj_Z(g^*𝒜) ⟶ F`. -/
def projToFunctor {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) :
    yoneda.obj (projObj Â g (hc Z g)) ⟶ ρ.relativeProjFunctor hc :=
  yonedaEquiv.symm ((ρ.relativeProjFunctorEquiv hc _).symm (ρ.projPoint g _ (𝟙 _)))

/-- The morphism `projToFunctor` maps `s` to `projPoint g s`. -/
theorem relativeProjFunctorEquiv_projToFunctor {Z T : BigFppfOver B S hS}
    (g : yoneda.obj Z ⟶ X) (s : T ⟶ projObj Â g (hc Z g)) :
    ρ.relativeProjFunctorEquiv hc T ((ρ.projToFunctor hc g).app (op T) s) =
      ρ.projPoint g _ s := by
  refine (ρ.relativeProjFunctorEquiv_map hc s _).trans ?_
  rw [Equiv.apply_symm_apply, ← projPoint_comp, Category.comp_id]

/-- The square of `Proj_Z(g^*𝒜) ⟶ F` over `g : Z ⟶ X` commutes. -/
theorem projToFunctor_comp_relativeProjπ {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) :
    ρ.projToFunctor hc g ≫ ρ.relativeProjπ hc = yoneda.map (projHom Â g (hc Z g)) ≫ g := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, projToFunctor, Equiv.apply_symm_apply, relativeProjπ_app,
    Equiv.apply_symm_apply]
  rfl

/-- The relative Proj of `g^*𝒜` is `Z ×_X F` (Stacks 084B, second assertion). -/
theorem isPullback_projHom {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) :
    IsPullback (ρ.projToFunctor hc g) (yoneda.map (projHom Â g (hc Z g))) (ρ.relativeProjπ hc)
      g := by
  refine IsPullback.of_forall_isPullback_app fun T ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun α ↦ α.app T) (ρ.projToFunctor_comp_relativeProjπ hc g), ?_, ?_⟩
  · rintro s s' ⟨h1, h2⟩
    apply (ρ.projEquiv g (hc Z g) T.unop).injective
    refine Subtype.ext (Prod.ext h2 ?_)
    have := congrArg (ρ.relativeProjFunctorEquiv hc T.unop) h1
    rwa [relativeProjFunctorEquiv_projToFunctor, relativeProjFunctorEquiv_projToFunctor] at this
  · intro x t hxt
    have hξ : (ρ.relativeProjFunctorEquiv hc T.unop x).point = yoneda.map t ≫ g :=
      yonedaEquiv.injective hxt
    refine ⟨ρ.projHomOf g (hc Z g) t _ hξ, ?_, ρ.projHomOf_comp_projHom g (hc Z g) t _ hξ⟩
    apply (ρ.relativeProjFunctorEquiv hc T.unop).injective
    rw [relativeProjFunctorEquiv_projToFunctor]
    exact ρ.projPoint_projHomOf g (hc Z g) t _ hξ

/-- The presentation of `π : F ⟶ X` as a relative Proj over the scheme points that belongs to
cartesian squares `Proj_T(f^*𝒜) = T ×_X F`. -/
def relativeProjPointsOfIsPullback {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : F ⟶ X}
    (φ : ∀ (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X),
      yoneda.obj (projObj Â f (hc T f)) ⟶ F)
    (hφ : ∀ (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X),
      IsPullback (φ T f) (yoneda.map (projHom Â f (hc T f))) π f) :
    RelativeProjPoints B S hS π where
  algebra := Â
  fibre T f := projObj Â f (hc T f)
  fibreIso _ _ := Iso.refl _
  fibreHom T f := projHom Â f (hc T f)
  fibreHom_comp _ _ := (Category.id_comp _).symm
  fibreToSpace := φ
  isPullback := hφ

/-- The functor of quadruples, presented as a relative Proj over the scheme points of `X`. -/
def relativeProjPoints : RelativeProjPoints B S hS (ρ.relativeProjπ hc) :=
  relativeProjPointsOfIsPullback hc (fun _ f ↦ ρ.projToFunctor hc f)
    (fun _ f ↦ ρ.isPullback_projHom hc f)

/-- The graded algebra of `relativeProjPoints` at `f`. -/
@[simp] theorem relativeProjPoints_algebra (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    (ρ.relativeProjPoints hc).algebra T f = Â T f :=
  rfl

/-! ### Compatibility with base change -/

/-- The morphism `Proj_{Z'}((g ∘ h)^*𝒜) ⟶ Proj_Z(g^*𝒜)` over `h : Z' ⟶ Z`. -/
def projComparison {Z Z' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) (h : Z' ⟶ Z) :
    projObj Â (yoneda.map h ≫ g) (hc Z' _) ⟶ projObj Â g (hc Z g) :=
  (ρ.relativeProjPoints hc).fibreComparison Z g h

/-- The relative Proj over `Z'` is the base change of that over `Z`, compatibly with the morphisms
to `F` (Stacks 084B, third assertion). -/
theorem isPullback_projComparison {Z Z' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (h : Z' ⟶ Z) :
    IsPullback (ρ.projComparison hc g h) (projHom Â (yoneda.map h ≫ g) (hc Z' _))
      (projHom Â g (hc Z g)) h ∧
      yoneda.map (ρ.projComparison hc g h) ≫ ρ.projToFunctor hc g =
        ρ.projToFunctor hc (yoneda.map h ≫ g) :=
  ⟨(ρ.relativeProjPoints hc).isPullback_fibreComparison_site Z g h,
    (ρ.relativeProjPoints hc).map_fibreComparison_comp_fibreToSpace Z g h⟩

/-! ### The limit over quasi-compact schemes -/

section Quadruple

variable (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)

include hc hX in
/-- The values of `quadrupleFunctor` are `u`-small. -/
theorem small_quadrupleFunctor (T : BigFppfOver B S hS) :
    Small.{u} (SiteQcExtension ρ.functor T) := by
  have := ρ.small_limPoint hc T
  exact small_of_injective (ρ.limPointEquiv hX T).symm.injective

/-- **Stacks 084A.**  The functor `quadrupleFunctor` with values in `Type u`. -/
def quadrupleSpace : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  haveI : FunctorToTypes.Small.{u} ρ.quadrupleFunctor := fun T ↦
    ρ.small_quadrupleFunctor hc hX T.unop
  FunctorToTypes.shrink.{u} ρ.quadrupleFunctor

/-- The elements of `quadrupleSpace` over `T`. -/
def quadrupleSpaceEquiv (T : BigFppfOver B S hS) :
    (ρ.quadrupleSpace hc hX).obj (op T) ≃ SiteQcExtension ρ.functor T :=
  haveI := ρ.small_quadrupleFunctor hc hX T
  (equivShrink.{u} (SiteQcExtension ρ.functor T)).symm

/-- The bijection `quadrupleSpaceEquiv` commutes with restriction. -/
theorem quadrupleSpaceEquiv_map {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (x : (ρ.quadrupleSpace hc hX).obj (op T)) :
    ρ.quadrupleSpaceEquiv hc hX T' ((ρ.quadrupleSpace hc hX).map τ.op x) =
      (ρ.quadrupleSpaceEquiv hc hX T x).pullback τ := by
  have := ρ.small_quadrupleFunctor hc hX T
  have := ρ.small_quadrupleFunctor hc hX T'
  exact (equivShrink _).symm_apply_apply _

/-- The bijection between the values of `relativeProjFunctor` and `quadrupleSpace`. -/
def relativeProjFunctorEquivQuadruple (T : BigFppfOver B S hS) :
    (ρ.relativeProjFunctor hc).obj (op T) ≃ (ρ.quadrupleSpace hc hX).obj (op T) :=
  (ρ.relativeProjFunctorEquiv hc T).trans
    ((ρ.limPointEquiv hX T).trans (ρ.quadrupleSpaceEquiv hc hX T).symm)

/-- The bijection `relativeProjFunctorEquivQuadruple` is induced by `limPointEquiv`. -/
theorem quadrupleSpaceEquiv_relativeProjFunctorEquivQuadruple (T : BigFppfOver B S hS)
    (x : (ρ.relativeProjFunctor hc).obj (op T)) :
    ρ.quadrupleSpaceEquiv hc hX T (ρ.relativeProjFunctorEquivQuadruple hc hX T x) =
      ρ.limPointEquiv hX T (ρ.relativeProjFunctorEquiv hc T x) :=
  Equiv.apply_symm_apply _ _

/-- The bijection `relativeProjFunctorEquivQuadruple` commutes with restriction. -/
theorem relativeProjFunctorEquivQuadruple_map {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (x : (ρ.relativeProjFunctor hc).obj (op T)) :
    ρ.relativeProjFunctorEquivQuadruple hc hX T' ((ρ.relativeProjFunctor hc).map τ.op x) =
      (ρ.quadrupleSpace hc hX).map τ.op (ρ.relativeProjFunctorEquivQuadruple hc hX T x) := by
  apply (ρ.quadrupleSpaceEquiv hc hX T').injective
  rw [quadrupleSpaceEquiv_map, quadrupleSpaceEquiv_relativeProjFunctorEquivQuadruple,
    quadrupleSpaceEquiv_relativeProjFunctorEquivQuadruple, relativeProjFunctorEquiv_map]
  rfl

/-- The functors `relativeProjFunctor` and `quadrupleSpace` are isomorphic. -/
def quadrupleSpaceIso : ρ.relativeProjFunctor hc ≅ ρ.quadrupleSpace hc hX :=
  NatIso.ofComponents (fun T ↦ (ρ.relativeProjFunctorEquivQuadruple hc hX T.unop).toIso)
    (fun {_ _} τ ↦ by
      ext x
      exact ρ.relativeProjFunctorEquivQuadruple_map hc hX τ.unop x)

/-- The morphism `F ⟶ X`, which maps `(d, f, ℒ, ψ)` to `f`. -/
def quadrupleSpaceπ : ρ.quadrupleSpace hc hX ⟶ X :=
  (ρ.quadrupleSpaceIso hc hX).inv ≫ ρ.relativeProjπ hc

/-- The morphism `Proj_Z(g^*𝒜) ⟶ F`. -/
def projToQuadrupleSpace {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) :
    yoneda.obj (projObj Â g (hc Z g)) ⟶ ρ.quadrupleSpace hc hX :=
  ρ.projToFunctor hc g ≫ (ρ.quadrupleSpaceIso hc hX).hom

/-- The relative Proj of `g^*𝒜` is `Z ×_X F` (Stacks 084B, second assertion). -/
theorem isPullback_projToQuadrupleSpace {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X) :
    IsPullback (ρ.projToQuadrupleSpace hc hX g) (yoneda.map (projHom Â g (hc Z g)))
      (ρ.quadrupleSpaceπ hc hX) g :=
  (ρ.isPullback_projHom hc g).of_iso (Iso.refl _) (ρ.quadrupleSpaceIso hc hX) (Iso.refl _)
    (Iso.refl _) (by simp [projToQuadrupleSpace]) (by simp) (by simp [quadrupleSpaceπ])
    (by simp)

/-- The functor `quadrupleSpace`, presented as a relative Proj over the scheme points of `X`. -/
def quadrupleRelativeProjPoints : RelativeProjPoints B S hS (ρ.quadrupleSpaceπ hc hX) :=
  relativeProjPointsOfIsPullback hc (fun _ f ↦ ρ.projToQuadrupleSpace hc hX f)
    (fun _ f ↦ ρ.isPullback_projToQuadrupleSpace hc hX f)

/-- The graded algebra of `quadrupleRelativeProjPoints` at `f`. -/
@[simp] theorem quadrupleRelativeProjPoints_algebra (T : BigFppfOver B S hS)
    (f : yoneda.obj T ⟶ X) : (ρ.quadrupleRelativeProjPoints hc hX).algebra T f = Â T f :=
  rfl

/-- If `X` is an algebraic space, then so is the functor of quadruples (Stacks 084B, first
assertion). -/
theorem isAlgebraicSpace_quadrupleSpace (hXa : IsAlgebraicSpace B S hS X) :
    IsAlgebraicSpace B S hS (ρ.quadrupleSpace hc hXa.isSheaf) :=
  (ρ.quadrupleRelativeProjPoints hc hXa.isSheaf).isAlgebraicSpace hXa

/-- The morphisms `Proj_Z(g^*𝒜) ⟶ F` are compatible with base change along `h : Z' ⟶ Z`. -/
theorem projToQuadrupleSpace_comp {Z Z' : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ X)
    (h : Z' ⟶ Z) :
    yoneda.map (ρ.projComparison hc g h) ≫ ρ.projToQuadrupleSpace hc hX g =
      ρ.projToQuadrupleSpace hc hX (yoneda.map h ≫ g) := by
  rw [projToQuadrupleSpace, projToQuadrupleSpace, ← Category.assoc,
    (ρ.isPullback_projComparison hc g h).2]

end Quadruple

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
