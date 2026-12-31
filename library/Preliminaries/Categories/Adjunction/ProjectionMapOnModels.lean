/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Adjunction.PullbackInternalHomLeftAdjoint

/-!
# The projection map on models

Let `L : D' ⥤ D` have a left adjoint `E` and let `μ : L(x ⊗ y) ≅ Lx ⊗ Ly`. The projection map is
`E(z ⊗ Ly) ⟶ Ez ⊗ y`. Suppose that `D` and `D'` receive functors `Q` and `Q'` from categories of
models. Let `E`, `L`, `- ⊗ P` and `μ` be given on models by functors `G ⊣ F`, `t`, `t'` and by a
morphism `m : F(K ⊗ P) ⟶ FK ⊗ FP`. If the projection map on models is an isomorphism
`G(W ⊗ FP) ≅ GW ⊗ P`, then so is the one of `QW` and `Q'P`.

For derived categories the models are complexes, `P` is K-flat, and `t` and `t'` are the total
tensor products with `FP` and `P`.

## Main definitions

* `CategoryTheory.PullbackInternalHom.IsTensorModel`: the morphism `m` gives `μ`.

## Main results

* `CategoryTheory.PullbackInternalHom.isIso_leftAdjointProjectionMap_of_isTensorModel`
-/

@[expose] public section

namespace CategoryTheory.PullbackInternalHom

variable {A A' D D' : Type*} [Category* A] [Category* A'] [Category* D] [Category* D']
  {T : D ⥤ D ⥤ D} {T' : D' ⥤ D' ⥤ D'} {L : D' ⥤ D}
  (μ : Functor.uncurry.obj T' ⋙ L ≅ L.prod L ⋙ Functor.uncurry.obj T)
  {Q : A ⥤ D} {Q' : A' ⥤ D'} {F : A' ⥤ A} (φ : Q' ⋙ L ⟶ F ⋙ Q)
  {P : A'} {t : A ⥤ A} {t' : A' ⥤ A'} (m : t' ⋙ F ⟶ F ⋙ t)
  (c : Q ⋙ T.flip.obj (Q.obj (F.obj P)) ≅ t ⋙ Q) (c' : Q' ⋙ T'.flip.obj (Q'.obj P) ≅ t' ⋙ Q')

/-- The isomorphism `μ : L(Q'K ⊗ Q'P) ≅ LQ'K ⊗ LQ'P` is the class of `m : F(K ⊗ P) ⟶ FK ⊗ FP`: the
two agree after the comparisons `φ : LQ' ⟶ QF`, `c : QK ⊗ QFP ≅ Q(K ⊗ FP)` and
`c' : Q'K ⊗ Q'P ≅ Q'(K ⊗ P)`. -/
def IsTensorModel (K : A') : Prop :=
  μ.hom.app (Q'.obj K, Q'.obj P) ≫ (T.map (φ.app K)).app (L.obj (Q'.obj P)) ≫
    (T.obj (Q.obj (F.obj K))).map (φ.app P) ≫ c.hom.app (F.obj K) =
      L.map (c'.hom.app K) ≫ φ.app (t'.obj K) ≫ Q.map (m.app K)

/-- The composite `QK ⊗ x ⟶ QK ⊗ QFP ≅ Q(K ⊗ FP)` is natural in `K`. -/
private lemma tensorRight_naturality {x : D} (p : x ⟶ Q.obj (F.obj P)) {K K' : A} (g : K ⟶ K') :
    (T.map (Q.map g)).app x ≫ (T.obj (Q.obj K')).map p ≫ c.hom.app K' =
      (T.obj (Q.obj K)).map p ≫ c.hom.app K ≫ Q.map (t.map g) := by
  have h : (T.map (Q.map g)).app (Q.obj (F.obj P)) ≫ c.hom.app K' = c.hom.app K ≫ Q.map (t.map g) :=
    c.hom.naturality g
  rw [← NatTrans.naturality_assoc, h]

variable {μ φ m c c'}

/-- If `m` gives `μ` at `R`, then also at `K`, for a morphism `s : R ⟶ K` with `Q's` invertible. -/
theorem IsTensorModel.of_isIso {R K : A'} (h : IsTensorModel μ φ m c c' R) (s : R ⟶ K)
    [IsIso (Q'.map s)] : IsTensorModel μ φ m c c' K := by
  have h₁ := uncurry_natTrans_app_fst T' L L L T μ.hom (Q'.map s) (Q'.obj P)
  have h₂ := tensorRight_naturality c (φ.app P) (F.map s)
  have h₃ := congrArg L.map (c'.hom.naturality s)
  have h₄ := φ.naturality s
  have h₅ := φ.naturality (t'.map s)
  have h₆ := congrArg Q.map (m.naturality s)
  simp only [Functor.comp_map, Functor.flip_obj_map, Functor.map_comp, Functor.comp_obj,
    Functor.flip_obj_obj] at h₂ h₃ h₄ h₅ h₆
  rw [IsTensorModel] at h ⊢
  rw [← cancel_epi (L.map ((T'.map (Q'.map s)).app (Q'.obj P))), reassoc_of% h₁,
    ← NatTrans.comp_app_assoc, ← T.map_comp, h₄, T.map_comp, NatTrans.comp_app_assoc,
    h₂, reassoc_of% h, reassoc_of% h₃, reassoc_of% h₅, h₆]

/-- If `m` gives `μ` at `K`, then `μ` at an object `x ≅ Q'K` is given by `m` as well. -/
private lemma IsTensorModel.hom_app_comp {K : A'} (h : IsTensorModel μ φ m c c' K) {x : D'}
    (g : x ⟶ Q'.obj K) :
    μ.hom.app (x, Q'.obj P) ≫ (T.map (L.map g)).app (L.obj (Q'.obj P)) ≫
        (T.map (φ.app K)).app (L.obj (Q'.obj P)) ≫
          (T.obj (Q.obj (F.obj K))).map (φ.app P) ≫ c.hom.app (F.obj K) =
      L.map ((T'.map g).app (Q'.obj P) ≫ c'.hom.app K) ≫ φ.app (t'.obj K) ≫ Q.map (m.app K) := by
  rw [← reassoc_of% uncurry_natTrans_app_fst T' L L L T μ.hom g (Q'.obj P)]
  simpa using congrArg (L.map ((T'.map g).app (Q'.obj P)) ≫ ·) h

/-- **The projection map on models.** Let `E ⊣ L` be given on models by `G ⊣ F`, through
`ψ : EQ ≅ Q'G` and compatibly with the units, and let `m` give `μ` at `GW`. If there is an
isomorphism `π : G(W ⊗ FP) ≅ GW ⊗ P` whose transpose followed by `m` is `W ⊗ FP ⟶ FGW ⊗ FP`, then
the projection map `E(QW ⊗ LQ'P) ⟶ EQW ⊗ Q'P` is an isomorphism. -/
theorem isIso_leftAdjointProjectionMap_of_isTensorModel {E : D ⥤ D'} {G : A ⥤ A'} (adj : E ⊣ L)
    (adj₀ : G ⊣ F) (ψ : Q ⋙ E ≅ G ⋙ Q')
    (hu : ∀ W, adj.unit.app (Q.obj W) ≫ L.map (ψ.hom.app W) ≫ φ.app (G.obj W) =
      Q.map (adj₀.unit.app W))
    {W : A} (h : IsTensorModel μ φ m c c' (G.obj W)) [IsIso (φ.app P)] [IsIso (φ.app (G.obj W))]
    (π : G.obj (t.obj W) ≅ t'.obj (G.obj W))
    (hπ : adj₀.unit.app (t.obj W) ≫ F.map π.hom ≫ m.app (G.obj W) = t.map (adj₀.unit.app W)) :
    IsIso (leftAdjointProjectionMap adj T' T μ (Q.obj W) (Q'.obj P)) := by
  let a : (T.obj (Q.obj W)).obj (L.obj (Q'.obj P)) ≅ Q.obj (t.obj W) :=
    (T.obj (Q.obj W)).mapIso (asIso (φ.app P)) ≪≫ c.app W
  let b : (T'.obj (E.obj (Q.obj W))).obj (Q'.obj P) ≅ Q'.obj (t'.obj (G.obj W)) :=
    (T'.mapIso (ψ.app W)).app _ ≪≫ c'.app (G.obj W)
  refine isIso_leftAdjointProjectionMap_of_unit_comp adj T' T μ
    (E.mapIso a ≪≫ ψ.app (t.obj W) ≪≫ Q'.mapIso π ≪≫ b.symm) ?_
  have hb := h.hom_app_comp (x := E.obj (Q.obj W)) (ψ.hom.app W)
  have hb' : b.inv ≫ (T'.map (ψ.hom.app W)).app (Q'.obj P) ≫ c'.hom.app (G.obj W) = 𝟙 _ :=
    b.inv_hom_id
  have h₁ := adj.unit.naturality a.hom
  have h₂ := tensorRight_naturality c (φ.app P) (adj₀.unit.app W)
  have h₃ := φ.naturality π.hom
  have h₄ := congrArg Q.map hπ
  have h₅ := congrArg (fun x ↦ (T.map x).app (L.obj (Q'.obj P))) (hu W)
  simp only [Functor.map_comp, Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj,
    NatTrans.comp_app] at h₁ h₂ h₃ h₄ h₅
  rw [← cancel_mono (μ.hom.app (E.obj (Q.obj W), Q'.obj P)),
    ← cancel_mono ((T.map (L.map (ψ.hom.app W))).app (L.obj (Q'.obj P)) ≫
      (T.map (φ.app (G.obj W))).app (L.obj (Q'.obj P)) ≫
        (T.obj (Q.obj (F.obj (G.obj W)))).map (φ.app P) ≫ c.hom.app (F.obj (G.obj W)))]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [hb, ← L.map_comp_assoc b.inv, hb', L.map_id, Category.id_comp, ← reassoc_of% h₁,
    reassoc_of% h₃, reassoc_of% (hu (t.obj W)), h₄, reassoc_of% h₅, h₂]
  simp [a]

end CategoryTheory.PullbackInternalHom

end
