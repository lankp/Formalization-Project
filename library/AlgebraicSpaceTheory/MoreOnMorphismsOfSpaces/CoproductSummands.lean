/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductClopenSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The summands of a coproduct of algebraic spaces

## Main results

* `CategoryTheory.Subfunctor.isPullback_yoneda_of_forall_exists`: a criterion for a subobject of a
  scheme to be the inverse image of a subfunctor.
* `Sheaf.mono_hom_cofan_inj`, `Space.isOpenSubspace_range_cofan_inj`: a summand of a coproduct is an
  open subspace.
* `Space.isFinite_isIso_comp`: the composite of an isomorphism and a finite morphism is finite.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

/-- Let `G` be a subfunctor of `F`, `x` a section of `F` over `W` and `p : W₀ ⟶ W` a monomorphism
such that `x` restricts to a section `y` of `G` over `W₀`.  If each morphism `T ⟶ W` that takes `x`
to a section of `G` factors through `p`, then `W₀` is the inverse image of `G` under `x`. -/
theorem CategoryTheory.Subfunctor.isPullback_yoneda_of_forall_exists {C : Type u} [Category.{w} C]
    {F : Cᵒᵖ ⥤ Type w} (G : Subfunctor F) {W W₀ : C} (p : W₀ ⟶ W) [Mono p]
    (x : F.obj (op W)) (y : G.toFunctor.obj (op W₀)) (hy : (y : F.obj (op W₀)) = F.map p.op x)
    (hx : ∀ (T : C) (t : T ⟶ W), F.map t.op x ∈ G.obj (op T) → ∃ t' : T ⟶ W₀, t' ≫ p = t) :
    IsPullback (yonedaEquiv.symm y) (yoneda.map p) G.ι (yonedaEquiv.symm x) := by
  refine .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · refine congrArg (·.app T) (?_ : yonedaEquiv.symm y ≫ G.ι = yoneda.map p ≫ yonedaEquiv.symm x)
    exact (yonedaEquiv_symm_naturality_right _ _ _).trans <|
      (congrArg yonedaEquiv.symm hy).trans (yonedaEquiv_symm_naturality_left _ _ _).symm
  · exact fun s t h ↦ (cancel_mono p).mp h.2
  · intro z t hz
    have hz' : (z : F.obj T) = F.map t.op x := hz
    obtain ⟨t', rfl⟩ := hx T.unop t (hz' ▸ z.2)
    refine ⟨t', Subtype.ext ?_, rfl⟩
    exact (congrArg (F.map t'.op) hy).trans <|
      (ConcreteCategory.congr_hom (F.map_comp p.op t'.op) x).symm.trans hz'.symm

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type w}
  {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}

/-- The inclusion of a summand in a coproduct of sheaves on the big fppf site is a monomorphism of
presheaves. -/
theorem Sheaf.mono_hom_cofan_inj (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι)) (i : I) :
    Mono (ι i).hom := by
  have : Mono (ι i) := Sheaf.mono_cofan_inj_bigFppfOver ι hP i
  rw [NatTrans.mono_iff_mono_app]
  exact fun T ↦ (mono_iff_injective _).mpr (CategoryTheory.Sheaf.injective_app_of_mono (ι i) T.unop)

/-- A summand of a coproduct of sheaves on the big fppf site that is an algebraic space is an open
subspace of the coproduct. -/
theorem Space.isOpenSubspace_range_cofan_inj (ι : ∀ i, F i ⟶ P) (hP : IsColimit (Cofan.mk P ι))
    (i : I) (hi : IsAlgebraicSpace B S hS (F i).obj) :
    Space.IsOpenSubspace B S hS (Subfunctor.range (ι i).hom) := by
  have := Sheaf.mono_hom_cofan_inj ι hP i
  refine ⟨hi.of_iso (asIso (Subfunctor.toRange (ι i).hom)),
    MorphismProperty.relative.of_exists fun {W} t ↦ ?_⟩
  obtain ⟨W', p, hp, hz, -, -, hW⟩ :=
    Sheaf.exists_clopen_decomposition_of_isColimit_cofan ι hP W (yonedaEquiv t)
  obtain ⟨z, hz⟩ := hz i
  have : Mono (p i) :=
    have := hp i
    (BigFppfOver.toScheme B S hS).mono_of_mono_map (IsOpenImmersion.mono _)
  have h := Subfunctor.isPullback_yoneda_of_forall_exists (Subfunctor.range (ι i).hom) (p i)
    (yonedaEquiv t) ⟨_, z, hz⟩ rfl fun T s hs ↦ hW i T s hs
  rw [Equiv.symm_apply_apply] at h
  exact ⟨W' i, _, p i, h, hp i⟩

/-- The composite of an isomorphism and a finite morphism of algebraic spaces is finite. -/
theorem Space.isFinite_isIso_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : X ⟶ Y) [IsIso e]
    {f : Y ⟶ Z} (hf : Space.IsFinite B S hS f) : Space.IsFinite B S hS (e ≫ f) :=
  isFinite_of_isPullback B S hS (.of_horiz_isIso ⟨by rw [Category.comp_id]⟩ :
    IsPullback e (e ≫ f) f (𝟙 Z)) hf

end AlgebraicGeometry
