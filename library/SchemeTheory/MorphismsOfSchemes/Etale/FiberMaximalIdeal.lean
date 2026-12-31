/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Etale/FiberMaximalIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Fiber

/-!
# Maximal ideals of the local rings of a morphism with étale fibres

* `AlgebraicGeometry.map_maximalIdeal_eq_of_etale_fibers`: if every fibre of `f : X ⟶ S` is étale
  over the residue field, the extension of the maximal ideal of `𝒪_{S,f(x)}` to `𝒪_{X,x}` is the
  maximal ideal.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- The isomorphisms of stalks given by `Inseparable x y` and by `Inseparable y x` are inverse to
each other. -/
private lemma stalkCongr_hom_comp_stalkCongr_hom {Z : TopCat.{u}}
    (F : TopCat.Presheaf CommRingCat.{u} Z) {x y : Z}
    (e₁ : Inseparable x y) (e₂ : Inseparable y x) {W : CommRingCat.{u}}
    (k : F.stalk x ⟶ W) :
    (F.stalkCongr e₁).hom ≫ (F.stalkCongr e₂).hom ≫ k = k := by
  rw [show (F.stalkCongr e₂).hom = (F.stalkCongr e₁).inv from rfl, Iso.hom_inv_id_assoc]

/-- A scheme formally unramified and locally of finite type over a field has zero maximal ideal
in every local ring. -/
private lemma maximalIdeal_stalk_eq_bot_of_unramified
    {K : Type u} [Field K] {X : Scheme.{u}} (g : X ⟶ Spec (.of K))
    [FormallyUnramified g] [LocallyOfFiniteType g] (x : X) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) = ⊥ := by
  have hbase : IsLocalRing.maximalIdeal ((Spec (.of K)).presheaf.stalk (g x)) = ⊥ := by
    let e : (Spec (.of K)).presheaf.stalk (g x) ≅ CommRingCat.of K :=
      (Spec (.of K)).presheaf.stalkCongr (.of_eq (Subsingleton.elim _ _)) ≪≫
        stalkClosedPointIso (.of K)
    exact (Ideal.map_eq_bot_iff_of_injective (ConcreteCategory.bijective_of_isIso e.hom).1).mp
      ((IsLocalRing.map_maximalIdeal_of_surjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2).trans IsLocalRing.maximalIdeal_eq_bot)
  have hft := LocallyOfFiniteType.stalkMap g x
  have hfu := FormallyUnramified.stalkMap g x
  algebraize [(g.stalkMap x).hom]
  have : IsLocalHom (algebraMap ((Spec (.of K)).presheaf.stalk (g x))
      (X.presheaf.stalk x)) := inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := (Spec (.of K)).presheaf.stalk (g x)),
    hbase, Ideal.map_bot]

/-- A local homomorphism `q : 𝒪_{X,x} ⟶ Q` whose composition with `𝒪_{S,f(x)} ⟶ 𝒪_{X,x}` factors
through `κ(f(x))` gives a morphism from `Spec Q` to the fibre, which sends the closed point to `x`.
-/
private lemma exists_specHom_fiber {X S : Scheme.{u}} (f : X ⟶ S) (x : X) {Q : CommRingCat.{u}}
    [IsLocalRing Q] (q : X.presheaf.stalk x ⟶ Q) [IsLocalHom q.hom] (b : S.residueField (f x) ⟶ Q)
    (hb : S.residue (f x) ≫ b = f.stalkMap x ≫ q) :
    ∃ t : Spec Q ⟶ f.fiber (f x), t ≫ f.fiberι (f x) = Spec.map q ≫ X.fromSpecStalk x ∧
      t (IsLocalRing.closedPoint Q) = f.asFiber x := by
  let t : Spec Q ⟶ f.fiber (f x) := pullback.lift
    (Spec.map q ≫ X.fromSpecStalk x) (Spec.map b) (by
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
        ← Spec.map_comp_assoc, ← hb, Spec.map_comp_assoc]
      rfl)
  have ht : t ≫ f.fiberι (f x) = Spec.map q ≫ X.fromSpecStalk x := pullback.lift_fst ..
  refine ⟨t, ht, (f.fiberι (f x)).isEmbedding.injective (Eq.trans ?_ (f.fiberι_asFiber x).symm)⟩
  change (t ≫ f.fiberι (f x)) (IsLocalRing.closedPoint Q) = x
  rw [ht]
  exact (Scheme.Hom.comp_apply (Spec.map q) (X.fromSpecStalk x) _).trans
    (by rw [Spec_closedPoint]; exact Scheme.fromSpecStalk_closedPoint)

/-- If `t : Spec Q ⟶ F` followed by `j : F ⟶ X` is the morphism given by a local homomorphism
`q : 𝒪_{X,x} ⟶ Q`, then `q` is the composition of the homomorphisms of local rings given by `j` and
`t`. -/
private lemma stalkCongr_comp_stalkMap_comp_stalkClosedPointTo {X F : Scheme.{u}} (j : F ⟶ X)
    {x : X} {Q : CommRingCat.{u}} [IsLocalRing Q] (q : X.presheaf.stalk x ⟶ Q) [IsLocalHom q.hom]
    (t : Spec Q ⟶ F) (ht : t ≫ j = Spec.map q ≫ X.fromSpecStalk x)
    (hx : Inseparable x (j (t (IsLocalRing.closedPoint Q)))) :
    (X.presheaf.stalkCongr hx).hom ≫ j.stalkMap (t (IsLocalRing.closedPoint Q)) ≫
      Scheme.stalkClosedPointTo t = q := by
  have he : SpecToEquivOfLocalRing X Q (t ≫ j) = ⟨x, q, inferInstance⟩ := by
    rw [ht]
    exact (SpecToEquivOfLocalRing X Q).apply_symm_apply ⟨x, q, inferInstance⟩
  obtain ⟨h, he⟩ := SpecToEquivOfLocalRing_eq_iff.mp he
  change Scheme.stalkClosedPointTo (t ≫ j) = _ at he
  rw [← Scheme.stalkClosedPointTo_comp, he]
  exact stalkCongr_hom_comp_stalkCongr_hom X.presheaf _ _ q

/-- If the maximal ideal of the local ring of the fibre at a point vanishes, then the extended
maximal ideal at that point is the maximal ideal. -/
private lemma map_maximalIdeal_eq_of_maximalIdeal_fiber_stalk_eq_bot
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (hf : IsLocalRing.maximalIdeal
      ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) = ⊥) :
    Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let I := Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))
  have hI : I ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := IsLocalRing.map_maximalIdeal_le _
  have : Nontrivial (X.presheaf.stalk x ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hI)
  let Q := CommRingCat.of (X.presheaf.stalk x ⧸ I)
  let q : X.presheaf.stalk x ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsLocalRing Q := IsLocalRing.of_surjective' q.hom Ideal.Quotient.mk_surjective
  have : IsLocalHom q.hom := IsLocalHom.of_surjective q.hom Ideal.Quotient.mk_surjective
  let b : S.residueField (f x) ⟶ Q := CommRingCat.ofHom
    (Ideal.Quotient.lift _ (q.hom.comp (f.stalkMap x).hom) fun _ ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  have hb : S.residue (f x) ≫ b = f.stalkMap x ≫ q := by ext; rfl
  obtain ⟨t, ht, hy⟩ := exists_specHom_fiber f x q b hb
  let y := t (IsLocalRing.closedPoint Q)
  have hxy : Inseparable x (f.fiberι (f x) y) :=
    .of_eq ((f.fiberι_asFiber x).symm.trans (congrArg (f.fiberι (f x)) hy.symm))
  refine le_antisymm hI fun r hr => Ideal.Quotient.eq_zero_iff_mem.mp ?_
  change q.hom r = 0
  rw [← stalkCongr_comp_stalkMap_comp_stalkClosedPointTo (f.fiberι (f x)) q t ht hxy]
  have hr' := IsLocalRing.map_maximalIdeal_le ((f.fiberι (f x)).stalkMap y).hom
    (Ideal.mem_map_of_mem _ (IsLocalRing.map_maximalIdeal_le
      (X.presheaf.stalkCongr hxy).hom.hom (Ideal.mem_map_of_mem _ hr)))
  have hfy : IsLocalRing.maximalIdeal ((f.fiber (f x)).presheaf.stalk y) = ⊥ := by
    rwa [show y = f.asFiber x from hy]
  rw [hfy, Ideal.mem_bot] at hr'
  change (Scheme.stalkClosedPointTo t).hom _ = 0
  exact (congrArg (Scheme.stalkClosedPointTo t).hom hr').trans (map_zero _)

/-- If every fibre of `f : X ⟶ S` is étale over the residue field, the extension of the maximal
ideal of `𝒪_{S,f(x)}` along the stalk map at `x` is the maximal ideal of `𝒪_{X,x}`. -/
public lemma map_maximalIdeal_eq_of_etale_fibers
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hfib : ∀ s : S, Etale (f.fiberToSpecResidueField s)) (x : X) :
    Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have := hfib (f x)
  exact map_maximalIdeal_eq_of_maximalIdeal_fiber_stalk_eq_bot f x
    (maximalIdeal_stalk_eq_bot_of_unramified (K := S.residueField (f x))
      (f.fiberToSpecResidueField (f x)) (f.asFiber x))

end AlgebraicGeometry

end
