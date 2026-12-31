/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FactorThroughClosedSubspaceAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace

/-!
# Morphisms that factor through a closed subspace

A morphism `h : Y ⟶ X` of algebraic spaces factors through a closed subspace `Z` of `X` if and only
if, on every affine étale chart of `X`, the ideal of `Z` maps to zero in `Y`.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

/-- If `T` is the coproduct of the schemes `Y i`, then every point of `T` lies in the image of some
`Y i`. -/
theorem Scheme.exists_mem_range_of_coproductIso {I : Type u} (Y : I → Scheme.{u})
    (T : Scheme.{u}) (e : (∐ Y) ≅ T) (g : ∀ i, Y i ⟶ T)
    (hg : ∀ i, Sigma.ι Y i ≫ e.hom = g i) (x : T) :
    ∃ i, x ∈ Set.range (g i) := by
  rcases hiz : (sigmaMk Y).symm (e.inv.base x) with ⟨i, z⟩
  refine ⟨i, z, ?_⟩
  have hz : Sigma.ι Y i z = e.inv.base x := by
    rw [← sigmaMk_mk Y i z, ← hiz, Homeomorph.apply_symm_apply]
  rw [← hg i, Scheme.Hom.comp_apply, hz]
  exact congrArg (fun k : T ⟶ T ↦ k x) e.inv_hom_id

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `φ : P ⟶ U` be a morphism of schemes over `S`. An open covering `W i ⟶ U` has a base change
`Q i ⟶ P`: open immersions that generate a covering sieve, with morphisms `Q i ⟶ W i` over `U`. -/
theorem BigFppfOver.exists_openCover_lift_of_isOpenImmersion
    {I : Type v} {W : I → BigFppfOver B S hS} {U P : BigFppfOver B S hS}
    (j : ∀ i, W i ⟶ U)
    (hj : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj U,
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (j i)))
    (φ : P ⟶ U) :
    ∃ (Q : I → BigFppfOver B S hS) (π : ∀ i, Q i ⟶ P) (ψ : ∀ i, Q i ⟶ W i),
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (π i))) ∧
        Sieve.ofArrows Q π ∈ BigFppfOver.topology B S hS P ∧
        ∀ i, ψ i ≫ j i = π i ≫ φ := by
  have h i := (IsPullback.of_hasPullback φ (j i)).map (BigFppfOver.toScheme B S hS)
  have hπ i : IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (pullback.fst φ (j i))) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (h i).flip (hj i)
  refine ⟨fun i ↦ pullback φ (j i), fun i ↦ pullback.fst φ (j i), fun i ↦ pullback.snd φ (j i),
    hπ, ?_, fun i ↦ pullback.condition.symm⟩
  refine BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS _ hπ fun x ↦ ?_
  obtain ⟨i, y, hy⟩ := hcov ((BigFppfOver.toScheme B S hS).map φ x)
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (h i) x y hy.symm
  exact ⟨i, z, hz⟩

namespace Space

/-- The restriction along `m : V ⟶ a` of the section of `F` that `g` assigns to `k : a ⟶ c` is the
one it assigns to `m ≫ k`. -/
theorem map_op_app_eq_app_comp {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {c a V : BigFppfOver B S hS} (g : yoneda.obj c ⟶ F) (m : V ⟶ a) (k : a ⟶ c) :
    F.map m.op (g.app (op a) k) = g.app (op V) (m ≫ k) :=
  (g.naturality_apply (f := m.op) (x := k)).symm

/-- A morphism `τ : T ⟶ X` from a scheme lies in the closed subspace `Z` if every morphism of
schemes `a ⟶ T` that factors through an affine étale chart of `X` does. -/
private theorem yonedaEquiv_mem_obj_of_forall_isAffine
    (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1) {T : BigFppfOver B S hS}
    (τ : yoneda.obj T ⟶ X.1)
    (h : ∀ U : SmallEtale B S hS X.1, IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) →
      ∀ (a : BigFppfOver B S hS) (k : a ⟶ U.1.left) (m : a ⟶ T),
        yoneda.map k ≫ U.1.hom = yoneda.map m ≫ τ → U.1.hom.app (op a) k ∈ Z.1.obj (op a)) :
    yonedaEquiv τ ∈ Z.1.obj (op T) := by
  obtain ⟨UX, f, I, W, jj, e, hfS, hfE, hWaff, hje, hjimm, hjetale, -⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS X.1 X.2
  have hw : yoneda.map (hfE.rep.fst' τ) ≫ f = yoneda.map (hfE.rep.snd τ) ≫ τ := by
    rw [hfE.rep.map_fst' τ]
    exact hfE.rep.w τ
  refine mem_obj_of_surjective_etale B S hS X.2.isSheaf Z.1 Z.2.1.isSheaf
    (hfE.rep.snd τ) (hfS.property_snd τ) (hfE.property_snd τ) _ ?_
  rw [yonedaEquiv_naturality, ← hw, yonedaEquiv_yoneda_map_comp B S hS f (hfE.rep.fst' τ)]
  obtain ⟨Q, π, ψ, -, hsieve, hcomm⟩ :=
    BigFppfOver.exists_openCover_lift_of_isOpenImmersion B S hS jj hjimm
      (Scheme.exists_mem_range_of_coproductIso _ _ e _ hje) (hfE.rep.fst' τ)
  refine mem_obj_of_sieve_le B S hS X.2.isSheaf Z.1 Z.2.1.isSheaf _ _ hsieve ?_
  rintro V m ⟨_, l, p, ⟨i⟩, rfl⟩
  have hkey : (l ≫ π i) ≫ hfE.rep.fst' τ = (l ≫ ψ i) ≫ jj i := by
    rw [Category.assoc, ← hcomm i, Category.assoc]
  rw [map_op_app_eq_app_comp, hkey]
  refine h ⟨CostructuredArrow.mk (yoneda.map (jj i) ≫ f), hjetale i⟩ (hWaff i) V (l ≫ ψ i)
    ((l ≫ π i) ≫ hfE.rep.snd τ) ?_
  change yoneda.map (l ≫ ψ i) ≫ yoneda.map (jj i) ≫ f = _
  rw [← yoneda.map_comp_assoc, ← hkey, yoneda.map_comp, Category.assoc, hw, ← Category.assoc,
    ← yoneda.map_comp]

/-- Let `h : Y ⟶ X` be a morphism of algebraic spaces and `Z` a closed subspace of `X`. Then `h`
factors through `Z` if and only if, for every affine étale chart `U` of `X` and every morphism `k :
a ⟶ U` of schemes whose composite with `U ⟶ X` factors through `h`, the ideal of `Z` on `U` maps to
zero along `k`. -/
theorem exists_comp_eq_iff_forall_isAffine_definingIdealAt_le
    (X Y : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1) (h : Y ⟶ X) :
    (∃ g : Y ⟶ (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS),
        g ≫ ObjectProperty.homMk Z.1.ι = h) ↔
      ∀ (U : SmallEtale B S hS X.1),
        IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) →
        ∀ (a : BigFppfOver B S hS) (k : a ⟶ U.1.left) (y : yoneda.obj a ⟶ Y.1),
          yoneda.map k ≫ U.1.hom = y ≫ h.hom →
            definingIdealAt B S hS X Z (op U) ≤
              RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom := by
  refine ⟨fun ⟨g, hg⟩ U _ a k y hy ↦
    definingIdealAt_le_ker_of_comp_eq B S hS X Y Z h g hg U k y hy, fun hker ↦ ?_⟩
  have hrange : Subfunctor.range h.hom ≤ Z.1 := by
    rintro T _ ⟨x₀, rfl⟩
    have hx : h.hom.app T x₀ = yonedaEquiv (yonedaEquiv.symm x₀ ≫ h.hom) := by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hx]
    refine yonedaEquiv_mem_obj_of_forall_isAffine B S hS X Z _ fun U hU a k m hkm ↦ ?_
    rw [mem_obj_iff_definingIdealAt_le]
    exact hker U hU a k (yoneda.map m ≫ yonedaEquiv.symm x₀)
      (hkm.trans (Category.assoc _ _ _).symm)
  exact ⟨ObjectProperty.homMk (Subfunctor.lift h.hom hrange),
    ObjectProperty.hom_ext _ (Subfunctor.lift_ι h.hom hrange)⟩

end Space

end AlgebraicGeometry

end
